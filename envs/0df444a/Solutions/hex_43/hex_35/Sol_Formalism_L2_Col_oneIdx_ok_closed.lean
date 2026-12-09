-- Prove2me | solution 1 for Formalism.L2.Col.oneIdx_ok_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:31.048738+00:00
-- url     : https://prove2.me/submissions/f39e1bbf-4441-478a-a084-c34d046c7a84

import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Definitions.hex_b4.hex_07.Def_Formalism_LocalToGlobal_Columns_OneCosetSymmetricAndNonvanishing
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_11.hex_ff.Def_Formalism_LocalToGlobal_Columns_ReducedMatrixExtensionEntry
import Definitions.hex_51.hex_78.Def_Formalism_LocalToGlobal_Columns_FrameEntryAuxiliarySuperdiagonal
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_30.hex_12.Thm_Formalism_L2_Col_closedLevels_by_entries_holds
import Theorems.hex_47.hex_af.Thm_Formalism_L2_Col_liftFromResidueParabolicProduct_holds
import Theorems.hex_04.hex_5a.Thm_Formalism_L2_Col_ocbChrGLoc_holds
import Theorems.hex_5d.hex_fb.Thm_Formalism_L2_Col_ocbGrpGLoc_holds
import Theorems.hex_29.hex_5e.Thm_Formalism_L2_Col_oneCosetSymmetric_and_nonvanishing
import Theorems.hex_23.hex_b6.Thm_Formalism_L2_Col_oneIdx_ok
import Theorems.hex_83.hex_db.Thm_Formalism_L2_Col_ookCstR_base
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X R.m)
    {e : Fin R.m → X.Tau → ℚ} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied G.σ₀ e G.mu0 eta) (hW : Ch.WeilTied G.σ₀ G.xi0)
    (hval : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    {m2 : ℕ} (hm : R.m = m2 + 2) :
    (oneIdx (colLevSym Ch) (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) m2).Ok Ch sel (mu0 X.F X.E X.K S)
      (ookCstR Ch sel S G) G m2 := by
  have hB := ookCstR_base sel S hX hPr hCh h4 G hm
  have hJ := oneCosetSymmetric_and_nonvanishing G.σ₀ hB (ciMemG sel S) (liftFromResidueParabolicProduct_holds Ch sel _ _ m2) (ocbGrpGLoc_holds Ch sel _ _ m2)
    (ocbChrGLoc_holds Ch sel _ _ m2) (closedLevels_by_entries_holds X Pr R Ch m2 hm)
  exact oneIdx_ok sel S hX hPr hCh h4 G hT hW hval hm hJ.1 hJ.2
end Formalism.L2.Col
