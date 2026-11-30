-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.exists_global_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:28:21.023936+00:00
-- url     : https://prove2.me/submissions/7e335335-1c48-47b6-b3e7-f022cd8637fa

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_ZH_GlobalGen_proj_mul_self
import Theorems.hex_80.hex_ec.Thm_GlobalTheory_ZH_GlobalGen_sum_proj
import Theorems.hex_36.hex_1b.Thm_GlobalTheory_ZH_GlobalGen_FF_mem
import Theorems.hex_a0.hex_54.Thm_GlobalTheory_ZH_GlobalGen_exists_isSec
import Theorems.hex_0e.hex_22.Thm_GlobalTheory_ZH_GlobalGen_exists_open_spans
import Theorems.hex_0e.hex_70.Thm_GlobalTheory_ZH_GlobalGen_exists_global
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.admitted M U₀ → JacobsonSpace M.Z → ((∀ ξ : M.Z, S.IsoFree (S.TT M ξ) ∧ S.perp (S.TT M ξ) = S.HH M ξ) ∧ (∀ ξ z : M.Z, ξ ⤳ z → S.supI M z ⊆ S.supI M ξ) ∧ (∀ ξ ∈ U₀, S.TT M ξ = ⊥) ∧ (∀ (ξ : M.Z) (W : M.Z.Opens), ξ ∈ W → ∃ x ∈ W, IsClosed ({x} : Set M.Z) ∧ ξ ⤳ x ∧ S.supI M x = S.supI M ξ)) → (∀ (ξ : M.Z) (c : S.TT M ξ →+ ZMod S.N), S.FF (S.TT M ξ) c ≠ 0) → (∀ z : M.Z, IsClosed ({z} : Set M.Z) → EE.E z = Submodule.span (M.O z) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)}) → (∀ (ξ : M.Z) (c : S.TT M ξ →+ ZMod S.N) (k : _) (i : S.J) (z : M.Z), S.supI M ξ ⊆ S.supI M z → ∀ x₀ ∈ S.supI M z, ∀ v ∈ EE.E z, S.FF _ c k / S.th x₀ * ((fun j => algebraMap o Ω (S.proj _ c i j)) ⬝ᵥ v) ∈ M.O z) → ∃ (n a : ℕ) (GG : Fin n → S.J → S.R), ∀ z : M.Z, ∀ x₀ ∈ S.supI M z, ∀ w : S.J → Ω, w ∈ Submodule.span (M.O z) (Set.range fun k j => (GG k j : Ω) / S.th x₀ ^ a) ↔ ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z := by
  intro o Ω _ _ _ hB S M U₀ EE hAdm _ ⟨hiso, _, _, hcl⟩ hne hE hsec
  have := hB.ded
  have key := exists_global EE (t := S.th) S.R S.th_mem fun ξ => ?_
  · obtain ⟨A, hA, a, G, h1, h2, h3⟩ := key
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    refine ⟨n, a, fun k j => ⟨G (e.symm k) j, h1 _ _⟩, fun z x hx w => ⟨fun hw v hv => ?_, fun hw => ?_⟩⟩
    · have hle : Submodule.span (M.O z) (Set.range fun k j => G (e.symm k) j / S.th x ^ a) ≤ dualAt EE z := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact h2 _ z x hx
      rw [dotProduct_comm]
      exact hle hw v hv
    · have hw' : w ∈ dualAt EE z := fun v hv => dotProduct_comm w v ▸ hw v hv
      refine Submodule.span_mono ?_ (h3 z x hx hw')
      rintro _ ⟨k, rfl⟩
      exact ⟨e k, by simp⟩
  obtain ⟨z, -, hz, hξ, -⟩ := hcl ξ ⊤ trivial
  have hT := (hiso z).1
  have : Finite (S.TT M z →+ ZMod S.N) := DFunLike.finite _
  have := Fintype.ofFinite (S.TT M z →+ ZMod S.N)
  choose k hk using fun c => hAdm.2 _ c hT (hne z c) z
  obtain ⟨x, hx⟩ := hAdm.1.div z
  let I : Finset S.Gam := (Set.toFinite (S.supI M z)).toFinset
  have hI : ∀ i ∈ I, M.Div S.th i z := fun i hi => ((Set.toFinite (S.supI M z)).mem_toFinset).1 hi
  let g : (S.TT M z →+ ZMod S.N) × S.J → S.J → Ω := fun p j =>
    S.FF _ p.1 (k p.1) * algebraMap o Ω (S.proj _ p.1 p.2 j)
  have hg : ∀ p, ∃ C₀ : ℕ, ∀ C ≥ C₀, IsSec EE S.th (1 + I.card * C) fun j => (∏ i ∈ I, S.th i) ^ C * g p j := by
    intro p
    refine exists_isSec EE hAdm.1.div I (fun i hi => (hI i hi).1) (g p) fun z' hz' y hy v hv => ?_
    have h := hsec z p.1 (k p.1) p.2 z' (fun i hi => hz' i (((Set.toFinite (S.supI M z)).mem_toFinset).2 hi)) y hy v hv
    convert h using 1
    simp only [dotProduct, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose C₀ hC₀ using hg
  let C := Finset.univ.sup C₀
  have hspan : dualAt EE z ≤ Submodule.span (M.O z)
      (Set.range fun p j => (∏ i ∈ I, S.th i) ^ C * g p j / S.th x ^ (1 + I.card * C)) := by
    intro w hw
    let P : (S.TT M z →+ ZMod S.N) → Matrix S.J S.J Ω := fun c => (algebraMap o Ω).mapMatrix (S.proj _ c)
    have hP : ∑ c, P c * P c = 1 := by
      simp only [P, ← map_mul, proj_mul_self hT, ← map_sum, sum_proj hT, map_one]
    have e : w = ∑ c, ∑ i, (w ᵥ* P c) i • P c i := by
      simp only [← vecMul_eq_sum, vecMul_vecMul]
      rw [← vecMul_sum, hP, vecMul_one]
    rw [e]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun i _ => ?_
    have h1 : S.th x / S.FF _ c (k c) * (w ᵥ* P c) i ∈ M.O z := by
      have h := hw (fun j => S.th x / S.FF _ c (k c) * algebraMap o Ω (S.proj _ c j i))
        (by rw [hE z hz]; exact Submodule.subset_span ⟨c, k c, x, i, hk c, hx, rfl⟩)
      convert h using 1
      simp only [vecMul, dotProduct, Finset.mul_sum, P, RingHom.mapMatrix_apply, map_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∏ i ∈ I, S.th x / S.th i) ^ C ∈ M.O z := pow_mem (prod_mem fun i hi => (hI i hi).2 x) _
    have e2 : (w ᵥ* P c) i • P c i = (⟨_, mul_mem h1 h2⟩ : M.O z) •
        fun j => (∏ i ∈ I, S.th i) ^ C * g (c, i) j / S.th x ^ (1 + I.card * C) := by
      funext j
      have h3 := hx.1
      have h4 := (hk c).1
      have h5 : (∏ i ∈ I, S.th i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (hI i hi).1
      simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, Finset.prod_div_distrib, Finset.prod_const, div_pow,
        pow_add, pow_mul, g]
      have h6 : P c i j = algebraMap o Ω (S.proj _ c i j) := rfl
      rw [h6]
      field_simp
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, i), rfl⟩)
  obtain ⟨U, hU, hzU, h⟩ := exists_open_spans EE hx hspan
  refine ⟨U, hU, hξ.mem_open hU hzU, _, inferInstance, _, _, fun p j => ?_,
    fun p => hC₀ p C (Finset.le_sup (Finset.mem_univ p)), h⟩
  exact mul_mem (pow_mem (prod_mem fun i _ => S.th_mem i) _) (mul_mem (FF_mem _ _ _) (S.R.algebraMap_mem _))
end GlobalTheory.ZH.GlobalGen
