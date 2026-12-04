-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.carries_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:53:17.864637+00:00
-- url     : https://prove2.me/submissions/c7ebfeae-6c06-41ca-beba-b60734ab117a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_ba.hex_25.Thm_GlobalTheory_Mem_Col2_TilX_iniH_extM
import Theorems.hex_10.hex_11.Thm_GlobalTheory_Mem_Col2_TilX_hatL_ext
import Theorems.hex_96.hex_85.Thm_GlobalTheory_Mem_Col2_TilX_std_ext
import Theorems.hex_7a.hex_f0.Thm_GlobalTheory_Mem_Col2_TilX_extGL_inv_val
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_Mem_Col2_TilX_extM_mulVec_iL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {L : Submodule (𝓞 E) (Sp E n)} {M : Submodule (𝓞 E) (Sp E N)}
    (hM : ∀ x, x ∈ M ↔ iniH hN x ∈ L ∧ x (Br.iL hN) ∈ (1 : Submodule (𝓞 E) E)) {y : GL (Fin n) (AfE F E)}
    (hy : Formalism.L2.Herm.Carries y (stdLat E n) L) : Formalism.L2.Herm.Carries (extGL hN y) (stdLat E N) M := by
  intro x
  rw [hatL_ext hN hM, hatL_ext hN (std_ext hN), extGL_inv_val, iniH_extM, extM_mulVec_iL]
  exact and_congr (hy _) Iff.rfl
end GlobalTheory.Mem.Col2.TilX
