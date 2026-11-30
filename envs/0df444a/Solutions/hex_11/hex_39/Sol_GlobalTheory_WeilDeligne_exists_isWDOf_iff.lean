-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.exists_isWDOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:09:38.677639+00:00
-- url     : https://prove2.me/submissions/23429650-9619-42a1-ad5d-93952d72acc3

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_WeilDeligne_exists_isFrobSS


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
include hl
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (ht : IsTameChar t) :
    (∃ x : WD h, IsWDOf ι r x) ↔ ∃ N, IsMonodromy t r N := by
  constructor
  · rintro ⟨x, t', ht', φ, hφ, N, a, hN, -⟩
    obtain ⟨c, -, hc⟩ := ht'.exists_mul h hl ht
    exact ⟨_, hN.smul hc⟩
  · rintro ⟨N, hN⟩
    obtain ⟨a, ha⟩ := hN.exists_isFrobSS hl ht (deg_frob (h := h)) ι
    exact ⟨_, t, ht, _, deg_frob, N, a, hN, ha, rfl⟩
end GlobalTheory.WeilDeligne
