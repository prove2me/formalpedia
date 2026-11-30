-- Prove2me | solution 1 for GlobalTheory.WeightIrred.irred_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:27.733151+00:00
-- url     : https://prove2.me/submissions/6d686ce9-0609-4a4f-a201-b5d8157a74d8

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_59.hex_c6.Thm_GlobalTheory_WeightIrred_exists_perp
import Theorems.hex_ae.hex_02.Thm_GlobalTheory_WeightIrred_chi_smul_rho_mul_proj
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_8f.hex_fc.Thm_GlobalTheory_ThetaReal_nsmul_self
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_ZH_GlobalGen_proj_eq
import Theorems.hex_be.hex_1c.Thm_GlobalTheory_ZH_GlobalGen_sum_eq_zero_of_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_45.hex_72.Thm_GlobalTheory_ZH_RatModel_val_add
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_eb.hex_d2.Thm_GlobalTheory_linearIndependent_of_comm_smul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution [IsDomain o] (hc : Fintype.card S.J = S.N ^ S.g)
    (hcomm : ∀ a b, S.ρ a * S.ρ b = (S.ζ ^ (S.r * S.N)) ^ (S.r • eStd S.g _ a b).val • (S.ρ b * S.ρ a))
    {F : Type} [Field F] (y : o →+* F) {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (c : T →+ ZMod S.N)
    (W : Submodule F (S.J → F)) (hW : ∀ v ∈ W, ((S.proj T c).map y).mulVec v = v)
    (hst : ∀ h ∈ S.perp T, ∀ v ∈ W, ((S.ρ h).map y).mulVec v ∈ W) :
    W = ⊥ ∨ ∀ v, ((S.proj T c).map y).mulVec v = v → v ∈ W := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let Λ : Matrix S.J S.J o →+* Module.End F (S.J → F) :=
    (Matrix.toLinAlgEquiv' (R := F) (n := S.J)).toRingEquiv.toRingHom.comp y.mapMatrix
  have hΛ : ∀ M v, Λ M v = (M.map y).mulVec v := fun M v => Matrix.toLinAlgEquiv'_apply _ _
  have hΛs : ∀ (x : o) M, Λ (x • M) = y x • Λ M := fun x M => LinearMap.ext fun v => by
    rw [LinearMap.smul_apply, hΛ, hΛ, ← Matrix.smul_mulVec]
    congr 1
    ext i j
    simp
  simp only [← hΛ] at hW hst ⊢
  have hω : IsPrimitiveRoot (y (S.ζ ^ (S.r * S.N))) (S.r * S.N) := by
    have hω : IsPrimitiveRoot (S.ζ ^ (S.r * S.N)) (S.r * S.N) :=
      S.prim.pow (pow_pos (NeZero.pos _) 2) (sq _)
    have : NeZero ((S.r * S.N : ℕ) : F) := ⟨by simpa only [map_natCast] using (S.unit.map y).ne_zero⟩
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic _ y]
    exact (hω.isRoot_cyclotomic (NeZero.pos _)).map
  have hζ : y S.ζ ≠ 0 := ((S.prim.isUnit (pow_ne_zero _ (NeZero.ne (S.r * S.N)))).map y).ne_zero
  let ψ : ZMod (S.r * S.N) → F := fun x => y (S.ζ ^ (S.r * S.N)) ^ x.val
  have ψinj : Function.Injective ψ := fun x x' h =>
    ZMod.val_injective _ (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  have ψadd : ∀ x x', ψ (x + x') = ψ x * ψ x' := fun x x' => by
    simp only [ψ]
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hω.pow_eq_one).symm
  have ψ0 : ψ 0 = 1 := by simp [ψ]
  have comm : ∀ a b v, Λ (S.ρ a) (Λ (S.ρ b) v) = ψ (S.r • eStd S.g _ a b) • Λ (S.ρ b) (Λ (S.ρ a) v) :=
    fun a b v => by
      have := LinearMap.congr_fun (congrArg Λ (hcomm a b)) v
      rwa [hΛs, map_mul, map_mul, map_pow] at this
  have mul : ∀ a b, ∃ k : F, k ≠ 0 ∧ ∀ v, Λ (S.ρ a) (Λ (S.ρ b) v) = k • Λ (S.ρ (a + b)) v := fun a b => by
    obtain ⟨k, hk⟩ := S.ρ_mul a b
    refine ⟨y S.ζ ^ k, pow_ne_zero _ hζ, fun v => ?_⟩
    have := LinearMap.congr_fun (congrArg Λ hk) v
    rwa [hΛs, map_mul, map_pow] at this
  have inj : ∀ a, Function.Injective (Λ (S.ρ a)) := fun a v v' h => by
    obtain ⟨k, hk, h'⟩ := mul (-a) a
    rw [neg_add_cancel, S.ρ_one 0 (smul_zero _), map_one] at h'
    exact smul_right_injective _ hk ((h' v).symm.trans ((congrArg _ h).trans (h' v')))

  let σ : (Fin S.g ⊕ Fin S.g → ZMod S.N) → S.Gam := fun a i => ((a i).val : ZMod (S.r * S.N))
  have hli : LinearIndependent F fun a => Λ (S.ρ (σ a)) := by
    refine linearIndependent_of_comm_smul _ (fun a b => ψ (S.r • eStd S.g _ (σ a) (σ b))) (fun a => inj _)
      (fun a b v => comm _ _ v) fun a a' h => funext fun i => ?_
    have h1 : (1 : ZMod S.N).val = 1 := by
      have : Fact (1 < S.N) := ⟨S.N_ge⟩
      exact ZMod.val_one _
    have h2 : ∀ j, σ (Pi.single j 1) = Pi.single j 1 := fun j => funext fun l => by
      by_cases hl : l = j
      · subst hl; simp only [σ, Pi.single_eq_same, h1, Nat.cast_one]
      · simp [σ, hl]
    have h3 : S.r • σ a i = S.r • σ a' i := by
      rcases i with i | i
      · have := ψinj (congrFun h (Pi.single (.inr i) 1))
        rw [h2] at this
        simpa [eStd, Pi.single_apply] using this
      · have := ψinj (congrFun h (Pi.single (.inl i) 1))
        rw [h2] at this
        simpa [eStd, Pi.single_apply] using this
    simp only [σ, nsmul_eq_mul, ← Nat.cast_mul] at h3
    have h4 := Nat.ModEq.mul_left_cancel' (by have := S.r_pos; omega) ((ZMod.natCast_eq_natCast_iff _ _ _).1 h3)
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h4
    exact h4
  have hspan : Submodule.span F (Set.range fun a => Λ (S.ρ (σ a))) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_linearMap, Module.finrank_fintype_fun_eq_card, hc, ← pow_add]
    simp

  have := Fintype.ofFinite T
  have hu : ∀ t : T, y (chi S (c t)) • Λ (S.ρ t) u = u := fun t => by
    have := LinearMap.congr_fun (congrArg Λ (chi_smul_rho_mul_proj hT c t)) u
    rwa [hΛs, map_mul, LinearMap.smul_apply, Module.End.mul_apply, hW u huW] at this
  have hP : ∀ a, Λ (S.proj T c) (Λ (S.ρ a) u) ∈ W := fun a => by
    have e : Λ (S.proj T c) (Λ (S.ρ a) u) = y (Ring.inverse (Nat.card T : o)) •
        (∑ t : T, ψ (S.r • eStd S.g _ t a)) • Λ (S.ρ a) u := by
      rw [proj_eq, hΛs, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hΛs, LinearMap.smul_apply, comm, smul_comm, ← map_smul, hu]
    rw [e]
    refine W.smul_mem _ ?_
    by_cases h : ∀ t : T, S.r • eStd S.g _ t a = 0
    · obtain ⟨b, hb⟩ := exists_perp hT a h
      obtain ⟨k, hk, h'⟩ := mul (a - S.N • b) (S.N • b)
      rw [sub_add_cancel, S.ρ_one (S.N • b) (by rw [smul_smul, nsmul_self]), map_one] at h'
      refine W.smul_mem _ ((W.smul_mem_iff hk).1 ?_)
      rw [← h']
      exact hst _ hb u huW
    · obtain ⟨t, ht⟩ := not_forall.1 h
      rw [sum_eq_zero_of_mul (fun t : T => ψ (S.r • eStd S.g _ t a)) (a := t) (fun s t => ?_)
        (fun h => ht (ψinj (h.trans ψ0.symm))), zero_smul]
      · exact W.zero_mem
      · rw [← ψadd, ← smul_add]
        exact congrArg (fun x => ψ (S.r • x)) ((Weights.eLeft S.g _ a).map_add s t)
  intro v hv
  obtain ⟨f, hf⟩ : ∃ f : (S.J → F) →ₗ[F] (S.J → F), f u = v := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F hu0
    exact ⟨φ.smulRight v, by simp [hφ]⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (hspan ▸ Submodule.mem_top : f ∈ Submodule.span F (Set.range fun a => Λ (S.ρ (σ a))))
  rw [← hv, ← hf, ← hd, LinearMap.sum_apply, map_sum]
  refine W.sum_mem fun a _ => ?_
  rw [LinearMap.smul_apply, map_smul]
  exact W.smul_mem _ (hP _)
end GlobalTheory.WeightIrred
