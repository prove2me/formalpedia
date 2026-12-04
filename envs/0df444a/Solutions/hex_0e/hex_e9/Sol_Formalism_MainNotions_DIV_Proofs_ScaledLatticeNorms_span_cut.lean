-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:56.190544+00:00
-- url     : https://prove2.me/submissions/5ad49ac4-8e9a-4678-8202-ceca0cda1cea

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution {G : Type} [Group G] [Fintype G] (A : HLat K) (ρ : Representation K G A.V)
    (hG : IsGLat A ρ) (P : Pair K G) :
    Submodule.span K ((cut A ρ (eps P) A.L : Submodule (𝓞 K) A.V) : Set A.V) =
      LinearMap.range (ρ.asAlgebraHom (eps P)) := by
  set e := ρ.asAlgebraHom (eps P) with he
  have hHpos : 0 < Nat.card P.H := Nat.card_pos
  have hm : ((Nat.card P.H : ℕ) : K) ≠ 0 := by exact_mod_cast hHpos.ne'
  have hu : ∀ (h : P.H) (y : A.V), y ∈ A.L → (((P.chi h)⁻¹ : Kˣ) : K) • y ∈ A.L := by
    intro h y hy
    have h1 : ((P.chi h)⁻¹ : Kˣ) ^ Nat.card P.H = 1 := by
      rw [inv_pow, ← map_pow, pow_card_eq_one', map_one, inv_one]
    have hpow : (((P.chi h)⁻¹ : Kˣ) : K) ^ Nat.card P.H = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hui : IsIntegral ℤ (((P.chi h)⁻¹ : Kˣ) : K) :=
      IsIntegral.of_pow hHpos (by rw [hpow]; exact isIntegral_one)
    obtain ⟨o, ho⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 hui
    rw [← ho, algebraMap_smul]
    exact A.L.smul_mem o hy
  have hint : ∀ x ∈ A.L, ((Nat.card P.H : ℕ) : K) • e x ∈ A.L := by
    intro x hx
    rw [he, eps, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hm, one_smul, map_sum,
      LinearMap.sum_apply]
    refine Submodule.sum_mem _ (fun g _ => ?_)
    split
    · rename_i h
      rw [map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
        LinearMap.smul_apply]
      exact hu _ _ (hG.2.1 g x hx)
    · rw [map_zero, LinearMap.zero_apply]; exact A.L.zero_mem
  apply le_antisymm
  · rw [Submodule.span_le]; intro y hy; exact hy.2
  · rintro _ ⟨w, rfl⟩
    have hw : w ∈ Submodule.span K (A.L : Set A.V) := by rw [hG.1.2.2]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
        have hmem : ((Nat.card P.H : ℕ) : K) • e x ∈ cut A ρ (eps P) A.L :=
          ⟨hint x hx, ⟨((Nat.card P.H : ℕ) : K) • x, by rw [map_smul]⟩⟩
        have : e x = ((Nat.card P.H : ℕ) : K)⁻¹ • (((Nat.card P.H : ℕ) : K) • e x) := by
          rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
