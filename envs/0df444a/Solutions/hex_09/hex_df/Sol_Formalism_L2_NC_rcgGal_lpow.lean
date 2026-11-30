-- Prove2me | solution 1 for Formalism.L2.NC.rcgGal_lpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:22:09.527264+00:00
-- url     : https://prove2.me/submissions/61c72706-037c-4913-a6c9-3f7bfc57c34d

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace Formalism.L2.NC
theorem _root_.solution [IsTopologicalGroup (G E Ω)] [CompactSpace (G E Ω)] (c : Ω ≃+* Ω) (l : ℕ)
    (Q : Set (HeightOneSpectrum (𝓞 E))) (hO : IsOpen ((rcgKer c l Q : Subgroup (G E Ω)) : Set (G E Ω))) (x : RCGGal c l Q) : ∃ n : ℕ, x ^ (l ^ n) = 1 := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  let ι := Σ (A : Type) (_ : CommGroup A), {φ : G E Ω →* A // IsRcgChar c l Q φ}
  let U : ι → Set (G E Ω) := fun p => by
    let _ := p.2.1
    exact {h | p.2.2.1 h ≠ 1}
  have hUo : ∀ p, IsOpen (U p) := by
    intro p
    let _ := p.2.1
    have hk : IsClosed ((p.2.2.1.ker : Subgroup (G E Ω)) : Set (G E Ω)) :=
      Subgroup.isClosed_of_isOpen _ p.2.2.2.2.2.1
    exact hk.isOpen_compl
  have hK : IsCompact ((rcgKer c l Q : Set (G E Ω))ᶜ) := hO.isClosed_compl.isCompact
  have hcov : (rcgKer c l Q : Set (G E Ω))ᶜ ⊆ ⋃ p, U p := by
    intro h hh
    have hn : ¬ ∀ (A : Type) [CommGroup A] (φ : G E Ω →* A), IsRcgChar c l Q φ → φ h = 1 := hh
    push Not at hn
    obtain ⟨A, inst, φ, hφ, hne⟩ := hn
    exact Set.mem_iUnion.2 ⟨⟨A, inst, φ, hφ⟩, hne⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  have hord : ∀ p : ι, ∃ n : ℕ, (by letI := p.2.1; exact p.2.2.1 g ^ (l ^ n) = 1) := by
    intro p
    let _ := p.2.1
    exact p.2.2.2.2.1 (p.2.2.1 g)
  choose nf hnf using hord
  refine ⟨∑ p ∈ t, nf p, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  by_contra hnot
  obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.1 (ht hnot)
  let _ := p.2.1
  apply hmem
  show p.2.2.1 (g ^ (l ^ (∑ p ∈ t, nf p))) = 1
  obtain ⟨k, hk⟩ := pow_dvd_pow l (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp : nf p ≤ ∑ p ∈ t, nf p)
  rw [map_pow, hk, pow_mul, hnf p, one_pow]
end Formalism.L2.NC
