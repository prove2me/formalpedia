-- Prove2me | Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitALMap
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitALMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:53:23.012486+00:00
-- url     : https://prove2.me/theorems/067a871a-5fe3-55bb-af05-7a4be2dcb878
-- title:
--   Is Unit ALMap
-- statement:
--   Definitions and structural lemmas for Is Unit ALMap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/IsUnitALMap.lean

import Definitions.hex_77.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormalFormAgree
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
def ChiTors : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (Tf : FormsTiedSym D u Ch chOf)
    (c : (D.fm u).clsP), ∃ k : ℕ, 0 < k ∧
      ((((Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.chi (Tf.tilAd.ka c) : ℂˣ) : ℂ)) ^ k = 1
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
def tauLE (D : D7) (τ : D.what₂.Tau) : D.host.E →+* D.what₂.LL :=
  D.embE.comp (D.host.sigmaOf (D.eTau τ : D.R.GG) : D.host.E →+* D.host.E)
def AL (Tf : FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (τ : D.what₂.Tau) :
    Matrix (Fin (D.R.N D.R.m)) (Fin (D.R.N D.R.m)) D.what₂.LL :=
  (((((Tf.til.ga c).1)⁻¹ : GL (Fin (D.R.N D.R.m)) D.host.E) : Matrix _ _ D.host.E) * bZ u Tf.til.z0).map (tauLE D τ)
def PL (Tf : FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP)
    (F : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) D.what₂.LL) :
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) D.what₂.LL :=
  C (∏ τ, (AL Tf c τ).det ^ shiftOf (lamT u D.R.m) τ) * rowSubK (AL Tf c) F
end Formalism.L2.GlobalTheoryTheory.Br


