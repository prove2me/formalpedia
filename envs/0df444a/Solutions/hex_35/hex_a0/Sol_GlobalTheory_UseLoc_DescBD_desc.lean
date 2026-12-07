-- Prove2me | solution 1 for GlobalTheory.UseLoc.DescBD.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:05:38.423986+00:00
-- url     : https://prove2.me/submissions/db49e902-04cd-432b-bbb0-fd2ed4268277

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
import Definitions.hex_eb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDescentEnlargementCoefficients
import Theorems.hex_14.hex_42.Thm_GlobalTheory_UseLoc_DescBD_desc_abs
import Theorems.hex_34.hex_c4.Thm_GlobalTheory_UseLoc_DescBD_exists_retr
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_UseLoc_liftQ_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.DescBD
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UseLoc.DescBD
theorem _root_.solution {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1) {Γ : Type} [Group Γ] {k : ℕ}
    (N : Γ →* Matrix (Fin k) (Fin k) ↥(OL LL))
    (z : Γ → (Fin k → ↥LL.1) ⧸ stdG ↥(OL LL) ↥LL.1 k)
    (hz : (fun g => liftQ h k (z g)) ∈
      BD (stdLatG (O := ↥(OL LL')) (LL := ↥LL'.1) Subtype.val_injective (mapM (incO h) N))) :
    z ∈ BD (stdLatG (O := ↥(OL LL)) (LL := ↥LL.1) Subtype.val_injective N) := by
  obtain ⟨R, hR, hR1, hRO⟩ := exists_retr h
  exact desc_abs (O := ↥(OL LL)) (K := ↥LL.1) (O' := ↥(OL LL')) (K' := ↥LL'.1) Subtype.val_injective
    Subtype.val_injective (incO h) (IntermediateField.inclusion h).toRingHom (fun _ => rfl) R hR hR1
    (fun x => ⟨⟨R x, hRO _ x.2⟩, rfl⟩) N (liftQ h k) (liftQ_mk h k) z hz
end GlobalTheory.UseLoc.DescBD
