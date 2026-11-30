-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsMonodromy.weilDeligneParam_monodromy_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:13:40.9106+00:00
-- url     : https://prove2.me/submissions/2df3760f-6bc6-4d96-b317-11454505c3c3

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_7f.hex_6f.Thm_GlobalTheory_WeilDeligne_IsMonodromy_wdOf_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
namespace GlobalTheory.WeilDeligne
namespace IsMonodromy
theorem _root_.solution (ht : IsTameChar t) (hN : IsMonodromy t r N)
    (ι : Qbar l ≃+* ℂ) : (wdOf h hl ι r).mono0 ↔ N = 0 := by
  obtain ⟨a, ha, e⟩ := hN.wdOf_spec hl ht (deg_frob (h := h)) ι
  rw [e, WD.monodromyZero_ofWeilDeligneRepClass_iff, ha.1, map_eq_zero_iff _ (toEndC_injective ι)]
end IsMonodromy
end GlobalTheory.WeilDeligne
