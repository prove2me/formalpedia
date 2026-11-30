-- Prove2me | solution 1 for KStar.Ram.resDeg_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:44:38.246803+00:00
-- url     : https://prove2.me/submissions/30847f56-fc60-4155-b4f3-7db9d2da651c

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ResDeg
import Theorems.hex_75.hex_54.Thm_KStar_Ram_annihilator_charKer
import Theorems.hex_7f.hex_1d.Thm_KStar_Ram_localPart_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
private theorem relIndex_zpowers_dvd_iff {G : Type*} [CommGroup G] (K : Subgroup G) (u : G)
    (k : ℕ) : K.relIndex (Subgroup.zpowers u ⊔ K) ∣ k ↔ u ^ k ∈ K := by
  have h : K.relIndex (Subgroup.zpowers u) = orderOf (QuotientGroup.mk' K u) := by
    rw [← Nat.card_zpowers, ← MonoidHom.map_zpowers, ← Subgroup.relIndex_ker,
      QuotientGroup.ker_mk']
  rw [Subgroup.relIndex_sup_right, h, orderOf_dvd_iff_pow_eq_one, ← map_pow,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
omit [NeZero N] in
private theorem mem_charKer_iff' (X : Subgroup (DirichletCharacter ℂ N)) (u : (ZMod N)ˣ) :
    u ∈ charKer X ↔ ∀ ψ ∈ X, ψ (u : ZMod N) = 1 := by
  simp only [charKer, Subgroup.mem_iInf, MonoidHom.mem_ker, ← Units.val_eq_one,
    MulChar.coe_toUnitHom]
private theorem mem_annihilator_inertia_sup (X : Subgroup (DirichletCharacter ℂ N))
    (ψ : DirichletCharacter ℂ N) :
    ψ ∈ annihilator ℂ ((inertiaUnits N l ⊔ charKer X : Subgroup (ZMod N)ˣ) : Set (ZMod N)ˣ) ↔
      ψ ∈ X ∧ ¬ l ∣ ψ.conductor := by
  obtain ⟨h1, h2⟩ := localPart_eq_one_iff l ψ
  rw [← h2, h1, mem_annihilator_iff]
  constructor
  · intro h
    refine ⟨?_, fun u hu => h u (Subgroup.mem_sup_left hu)⟩
    rw [← (annihilator_charKer X ⊥).1, mem_annihilator_iff]
    exact fun u hu => h u (Subgroup.mem_sup_right hu)
  · rintro ⟨hX, hI⟩ u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hu
    rw [Units.val_mul, map_mul, hI a ha, (mem_charKer_iff' X b).1 hb ψ hX, one_mul]
private theorem exists_frobUnit :
    ∃ u : (ZMod N)ˣ, decompUnits N l = Subgroup.zpowers u ⊔ inertiaUnits N l ∧
      ∀ ψ : DirichletCharacter ℂ N, ¬ l ∣ ψ.conductor →
        ψ (u : ZMod N) = ψ.primitiveCharacter (l : ZMod ψ.conductor) := by
  have hl : l.Prime := Fact.out
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Nat.ordCompl_dvd N l)
    (ZMod.unitOfCoprime l (Nat.coprime_ordCompl hl (NeZero.ne N)))
  refine ⟨u, ?_, fun ψ hψ => ?_⟩
  · unfold decompUnits inertiaUnits
    rw [← hu, ← MonoidHom.map_zpowers, Subgroup.comap_map_eq]
  · have hc : ψ.conductor ∣ ordCompl[l] N :=
      Nat.dvd_ordCompl_of_dvd_not_dvd ψ.conductor_dvd_level hψ
    have hu' : (ZMod.cast (u : ZMod N) : ZMod (ordCompl[l] N)) = (l : ZMod (ordCompl[l] N)) := by
      have := congrArg Units.val hu
      rwa [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    have h2 : (ZMod.cast (u : ZMod N) : ZMod ψ.conductor) = (l : ZMod ψ.conductor) := by
      have e := congrArg (fun f : ZMod N →+* ZMod ψ.conductor => f (u : ZMod N))
        (ZMod.castHom_comp hc (Nat.ordCompl_dvd N l))
      simp only [RingHom.comp_apply] at e
      rw [ZMod.castHom_apply (h := Nat.ordCompl_dvd N l), hu', map_natCast,
        ZMod.castHom_apply] at e
      exact e.symm
    rw [← h2, ← changeLevel_eq_cast_of_dvd _ ψ.conductor_dvd_level, changeLevel_primitiveCharacter]
private theorem resDeg_dvd_iff_unit {u : (ZMod N)ˣ}
    (hu : decompUnits N l = Subgroup.zpowers u ⊔ inertiaUnits N l)
    (X : Subgroup (DirichletCharacter ℂ N)) (k : ℕ) :
    resDeg l X ∣ k ↔ ∀ ψ ∈ X, ¬ l ∣ ψ.conductor → ψ (u : ZMod N) ^ k = 1 := by
  unfold resDeg
  rw [hu, sup_assoc, relIndex_zpowers_dvd_iff,
    ← (annihilator_charKer ⊥ (inertiaUnits N l ⊔ charKer X)).2.1, mem_charKer_iff']
  simp only [mem_annihilator_inertia_sup, Units.val_pow_eq_pow_val, map_pow, and_imp]
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (χ : DirichletCharacter ℂ N) (hχ : ¬ l ∣ χ.conductor) :
    resDeg l (Subgroup.zpowers χ) = orderOf (χ.primitiveCharacter (l : ZMod χ.conductor)) := by
  obtain ⟨u, hu, hv⟩ := exists_frobUnit (N := N) l
  have key : ∀ k, resDeg l (Subgroup.zpowers χ) ∣ k ↔ orderOf (χ (u : ZMod N)) ∣ k := by
    intro k
    rw [resDeg_dvd_iff_unit l hu, orderOf_dvd_iff_pow_eq_one]
    constructor
    · exact fun h => h χ (Subgroup.mem_zpowers χ) hχ
    · intro h ψ hψ _
      obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 hψ
      show (χ ^ m) (u : ZMod N) ^ k = 1
      rw [MulChar.pow_apply_coe, ← pow_mul, mul_comm, pow_mul, h, one_pow]
  rw [← hv χ hχ]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)
end KStar.Ram
