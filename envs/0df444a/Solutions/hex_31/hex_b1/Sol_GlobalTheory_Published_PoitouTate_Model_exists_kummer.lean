-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:51.046948+00:00
-- url     : https://prove2.me/submissions/f34b1284-e0d3-433b-add7-fc5b5bc55542

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {l : ℕ} [hl : Fact l.Prime] {r : ℕ} {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ r))
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F))
    (χ : Dec (F := F) A → ZMod (l ^ r)) (hχ : ∀ g h, χ (g * h) = χ g + χ h) (hc : Continuous χ) :
    ∃ (ϖ : 𝓞 F) (y : Ω) (κ : Dec (F := F) A → ZMod (l ^ r)) (z : Z2 (muLoc F l r A)),
      ϖ ∈ v.asIdeal ∧ ϖ ∉ v.asIdeal ^ 2 ∧ y ^ (l ^ r) = algebraMap F Ω (ϖ : F) ∧
      (∀ g : Dec (F := F) A, (g : G F Ω) y = ζ ^ (κ g).val * y) ∧
      ∀ g h, z.1 (g, h) = κ g * χ h := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero ((l : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hl.out.ne_zero⟩
  have hN : 0 < l ^ r := pow_pos hl.out.pos r
  have : NeZero (l ^ r) := ⟨hN.ne'⟩
  obtain ⟨ϖ, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ v.asIdeal v.ne_bot v.isPrime.ne_top 1
  rw [pow_one] at h1
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (ϖ : F)) hN
  have hϖ : (ϖ : F) ≠ 0 := fun e => h2 (by
    have : ϖ = 0 := by exact_mod_cast e
    rw [this]; exact zero_mem _)
  have hy0 : y ≠ 0 := fun e => hϖ (by
    rw [e, zero_pow hN.ne'] at hy
    exact (map_eq_zero _).1 hy.symm)
  have inj : ∀ a b : ZMod (l ^ r), ζ ^ a.val = ζ ^ b.val → a = b := fun a b e =>
    ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) e)
  have hval : ∀ n : ℕ, ζ ^ (n : ZMod (l ^ r)).val = ζ ^ n := fun n => by
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div n (l ^ r), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have ex : ∀ g : G F Ω, ∃ k : ZMod (l ^ r), g y = ζ ^ k.val * y := fun g => by
    have e : (g y / y) ^ (l ^ r) = 1 := by
      rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]
      rw [← hy]; exact pow_ne_zero _ hy0
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one e
    exact ⟨i, by rw [hval, hi, div_mul_cancel₀ _ hy0]⟩
  choose κ hκ using ex
  have hcyc : ∀ g : G F Ω, g ζ = ζ ^ ((cycMod F Ω l r g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)).val :=
    fun g => cyclotomicCharacter.spec (L := Ω) l (MulSemiringAction.toRingAut (G F Ω) Ω g) ζ
      hζ.pow_eq_one
  have hmul : ∀ g h : G F Ω, κ (g * h) = κ g + (cycMod F Ω l r g : ZMod (l ^ r)) * κ h := by
    intro g h
    apply inj
    apply mul_right_cancel₀ hy0
    rw [← hκ, AlgEquiv.mul_apply, hκ h, map_mul, map_pow, hκ g, hcyc, ← pow_mul, ← mul_assoc,
      ← pow_add, ← hval (_ + _)]
    congr 3
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  have hκc : Continuous κ := by
    refine (IsLocallyConstant.iff_eventually_eq κ).2 (fun g => ?_) |>.continuous
    have ho : IsOpen {σ : G F Ω | σ y = g y} := by
      have h0 : IsOpen ((MulAction.stabilizer (G F Ω) y : Subgroup (G F Ω)) : Set (G F Ω)) :=
        stabilizer_isOpen_of_isIntegral y
      have := h0.preimage (continuous_const_mul g⁻¹)
      convert this using 1
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
        mul_smul, inv_smul_eq_iff]
      rfl
    filter_upwards [ho.mem_nhds rfl] with σ hσ
    apply inj
    apply mul_right_cancel₀ hy0
    rw [← hκ, ← hκ]; exact hσ
  refine ⟨ϖ, y, fun g => κ g, ⟨fun p => κ p.1 * χ p.2,
    ((hκc.comp continuous_subtype_val).comp continuous_fst).mul (hc.comp continuous_snd),
    fun g h k => ?_⟩, h1, h2, hy, fun g => hκ g, fun _ _ => rfl⟩
  show (cycMod F Ω l r g : ZMod (l ^ r)) * (κ h * χ k) - κ ((g : G F Ω) * h) * χ k
    + κ g * χ (h * k) - κ g * χ h = 0
  rw [hmul, hχ]; ring
end GlobalTheory.Published.PoitouTate.Model
