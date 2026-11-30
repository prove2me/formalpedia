-- Prove2me | Definitions.hex_ab.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FrameCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FrameCount
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:31.771319+00:00
-- url     : https://prove2.me/theorems/ab965196-4c24-55c1-b565-973c0205fae5
-- title:
--   Frame Count
-- statement:
--   Definitions and structural lemmas for Frame Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FrameCount.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_3c.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KrullDimQuotientComapEq
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
noncomputable section
namespace UpperTheory.V.Alg.FrameCount
open ReciprocityTheory.Gal
variable {k Γ M : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M] [ContinuousConstSMul k M]
  (ρ : Representation k Γ M)
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M] [ContinuousConstSMul k M] in
theorem dOne_eq (a : Γ → M) : dOne ρ a = d1 ρ a := by
  funext p
  obtain ⟨s, t⟩ := p
  show a s + ρ s (a t) - a (s * t) = ρ s (a t) - a (s * t) + a s
  abel
variable (F : Frame Γ)
omit [IsTopologicalGroup Γ] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M] [ContinuousConstSMul k M] in
theorem mem_coboundaries_compact (x : F.C2 M) : x ∈ F.framedTwoCoboundaries ρ ↔
    ∃ (h : Γ → M) (y : F.T → M) (e : ∀ q, F.Gq q → M), IsLocallyConstant h ∧
    (∀ q, IsLocallyConstant (e q) ∧ (∀ s t, e q (s * t) = e q s + ρ (F.ψ q s) (e q t)) ∧ ∀ n ∈ F.N q, e q n = 0) ∧
    x.1 = dOne ρ h ∧ (∀ v s, x.2.1 v s = h (F.φ v s) - (ρ (F.φ v s) (y v) - y v)) ∧
    ∀ q s, x.2.2 q s = h (F.ψ q s) - e q s := by
  refine ⟨fun hx => ?_, fun hx => Submodule.subset_span hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    exact ⟨0, 0, 0, IsLocallyConstant.const 0, fun q => ⟨IsLocallyConstant.const 0, by simp, by simp⟩,
      by funext p; simp [dOne], by simp, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨h, y, e, a1, a2, a3, a4, a5⟩ := hx
    obtain ⟨h', y', e', b1, b2, b3, b4, b5⟩ := hx'
    refine ⟨h + h', y + y', e + e', a1.add b1, fun q => ⟨(a2 q).1.add (b2 q).1, fun s t => ?_, fun n hn => ?_⟩, ?_,
      fun v s => ?_, fun q s => ?_⟩
    · simp only [Pi.add_apply, (a2 q).2.1, (b2 q).2.1, map_add]; abel
    · simp [(a2 q).2.2 n hn, (b2 q).2.2 n hn]
    · rw [Prod.fst_add, a3, b3, dOne_eq, dOne_eq, dOne_eq, map_add]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, a4, b4, map_add]; abel
    · simp only [Prod.snd_add, Pi.add_apply, a5, b5]; abel
  | smul c x _ hx =>
    obtain ⟨h, y, e, a1, a2, a3, a4, a5⟩ := hx
    refine ⟨c • h, c • y, c • e, a1.comp (c • ·), fun q => ⟨(a2 q).1.comp (c • ·), fun s t => ?_, fun n hn => ?_⟩, ?_,
      fun v s => ?_, fun q s => ?_⟩
    · simp [(a2 q).2.1]
    · simp [(a2 q).2.2 n hn]
    · rw [Prod.smul_fst, a3, dOne_eq, dOne_eq, map_smul]
    · simp [a4, smul_sub]
    · simp [a5, smul_sub]
abbrev PP : Type := (∀ v, Z1 (ρ.comp (F.φ v) : Representation k _ M)) × ∀ q, Z1 (ρ.comp (F.ψ q) : Representation k _ M)
abbrev AA : Type := (∀ v, H1 (ρ.comp (F.φ v) : Representation k _ M)) ×
  ∀ q, H1 (ρ.comp (F.ψ q) : Representation k _ M) ⧸ H1ur (ρ.comp (F.ψ q) : Representation k _ M) (F.N q)
def piA : PP ρ F →ₗ[k] AA ρ F :=
  LinearMap.prodMap (LinearMap.pi fun v => (Submodule.mkQ _).comp (LinearMap.proj v))
    (LinearMap.pi fun q => (Submodule.mkQ _).comp ((Submodule.mkQ _).comp (LinearMap.proj q)))
def res1 : H1 ρ →ₗ[k] AA ρ F :=
  (LinearMap.pi fun v => resH1 ρ (F.φ v) (F.hφ v)).prod
    (LinearMap.pi fun q => (Submodule.mkQ _).comp (resH1 ρ (F.ψ q) (F.hψ q)))
def del0 : PP ρ F →ₗ[k] F.framedTwoCocycles ρ where
  toFun z := ⟨(0, fun v => (z.1 v).1, fun q => (z.2 q).1), IsLocallyConstant.const 0,
    fun v => (IsLocallyConstant.iff_continuous _).2 (z.1 v).2.1,
    fun q => (IsLocallyConstant.iff_continuous _).2 (z.2 q).2.1, by simp,
    fun v s t => by simp [dOne, (z.1 v).2.2 s t], fun q s t => by simp [dOne, (z.2 q).2.2 s t]⟩
  map_add' x y := Subtype.ext (Prod.ext (by simp) rfl)
  map_smul' c x := Subtype.ext (Prod.ext (by simp) rfl)
def del : PP ρ F →ₗ[k] F.Ob ρ := (Submodule.mkQ _).comp (del0 ρ F)
def fgt0 : F.framedTwoCocycles ρ →ₗ[k] Z2 ρ where
  toFun x := ⟨x.1.1, x.2.1.continuous, fun g h l => by
    have := x.2.2.2.2.1 g h l
    rw [← sub_eq_zero] at this
    rw [← this]; abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def fgt : F.Ob ρ →ₗ[k] H2 ρ :=
  Submodule.mapQ _ _ (fgt0 ρ F) fun x hx => by
    obtain ⟨h, y, e, a1, -, a3, -⟩ := (mem_coboundaries_compact ρ F _).1 hx
    exact (separated_dvr_second_cohomology_mem _ _).2 ⟨h, a1.continuous, by rw [← dOne_eq]; exact a3.symm⟩
def res2 : H2 ρ →ₗ[k] ((∀ v, H2 (ρ.comp (F.φ v) : Representation k _ M)) ×
    ∀ q, H2 (ρ.comp (F.ψ q) : Representation k _ M)) :=
  (LinearMap.pi fun v => resH2 ρ (F.φ v) (F.hφ v)).prod (LinearMap.pi fun q => resH2 ρ (F.ψ q) (F.hψ q))
end UpperTheory.V.Alg.FrameCount
end


