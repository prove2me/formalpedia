-- Prove2me | solution 1 for UpperTheory.V.Af.Sep.exists_hasSatGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:26.142516+00:00
-- url     : https://prove2.me/submissions/8f84fe1b-dee8-4695-90c5-9948b12146ff

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_d3.hex_af.Thm_UpperTheory_V_Af_exists_algSat_conj
import Theorems.hex_3c.hex_9a.Thm_UpperTheory_V_Af_Sep_hasSatGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {ρ' : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V'}
namespace UpperTheory.V.Af
namespace Sep
theorem _root_.solution {σ : ℂ ≃+* ℂ} (h : Sep σ ρ ρ') (h' : Sep σ.symm ρ' ρ) {B : Multiset ℂˣ} (hB : HasSatGL w ρ B) :
    ∃ B', HasSatGL w ρ' B' ∧ algSat n (normV w) B' = (algSat n (normV w) B).map σ := by
  obtain ⟨B', e⟩ := exists_algSat_conj (q := normV w) (qV_ne_zero w) n σ B
  exact ⟨B', h.hasSatGL h' hB e, e⟩
end Sep
end UpperTheory.V.Af
