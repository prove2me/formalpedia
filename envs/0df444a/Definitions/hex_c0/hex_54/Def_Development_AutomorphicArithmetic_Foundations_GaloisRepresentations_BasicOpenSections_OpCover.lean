-- Prove2me | Definitions.hex_c0.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_OpCover
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_OpCover
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:30.395026+00:00
-- url     : https://prove2.me/theorems/c054ec55-e7ff-5a0a-9675-bc9d49c77401
-- title:
--   Op Cover
-- statement:
--   Definitions and structural lemmas for Op Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/OpCover.lean

import Definitions.hex_82.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_CorrOpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et GlobalTheory.GalV
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt)
open UpperTheory.Gal.crystallineComparison (PtId fn)
namespace UpperTheory.Gal.Mod
def IsCover {p n : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of O))
    (T : Fin (n + 1) → crystallineComparison.Corr p Y) (H : HTower K) (γ : Fin (n + 1) → H.Γ) (δ : Fin (n + 1) → ℕ) : Prop :=
  ∃ e : H.Z ⟶ Y, IsPullback e H.q g (sp (algebraMap O K)) ∧ ∀ j, ∃ u : H.Y (γ j) ⟶ pullback (T j).p e,
    u ≫ pullback.snd _ _ = H.s (γ j) ∧ u ≫ pullback.fst _ _ ≫ (T j).r = H.t (γ j) ≫ e ∧ IsFinite u ∧ Etale u ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ pullback (T j).p e), (fib u x).ncard = δ j
def OpCover : Prop := ∀ (l : ℕ) [Fact l.Prime] {S S' : Scheme.{0}} (c c' : TranscendenceTraces.Corr S S') (u : c.Z ⟶ c'.Z) [IsFinite u] (δ : ℕ),
  c.w = Wt.const _ 1 → c'.w = Wt.const _ 1 → u ≫ c'.p = c.p → u ≫ c'.f = c.f → IsUnit (l : Γ(S, ⊤)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ c'.Z), (fib u x).ncard = δ) →
  ∀ k i : ℤ, c.opQ l k i = (δ : ℚ_[l]) • c'.opQ l k i
def ESCov : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (p f n : ℕ), p.Prime →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ¬ IsUnit (p : O) →
  ∀ (K : Type) [Field K] [Algebra O K] (κ : Type) [Field κ] [Algebra O κ], (p : K) ≠ 0 → algebraMap O κ ϖ = 0 →
    (∀ a : κ, a ^ p ^ f = a) →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (V : ValuationSubring Ω)
    (hV : ∀ a : O, algebraMap K Ω (algebraMap O K a) ∈ V)
    (kb : Type) [Field kb] [IsAlgClosed kb] [Algebra κ kb] (r : V →+* kb), Function.Surjective r →
    (∀ a : O, r ⟨_, hV a⟩ = algebraMap κ kb (algebraMap O κ a)) → IsUnit (l : kb) →
  ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of O)) [Smooth g] [IsProper g] (T : Fin (n + 1) → crystallineComparison.Corr p Y),
    (∀ j, (T j).r ≫ g = (T j).p ≫ g) → PtId p (p ^ f) n (fn g ϖ) T →
  ∀ (H : HTower K) (γ : Fin (n + 1) → H.Γ) (δ : Fin (n + 1) → ℕ), (∀ j, δ j ≠ 0) → IsCover g T H γ δ → (∀ j, ∃ A, IsCorrOp l (H.sΩ Ω (γ j)) (H.tΩ Ω (γ j)) A) →
  ∀ (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ v ∈ V, σ v ∈ V),
    ((∀ v : V, r ⟨σ v, hσ v v.2⟩ = r v) → galTotRep l Ω H.q σ = 1) ∧
    ((∀ v : V, r ⟨σ v, hσ v v.2⟩ = r v ^ p ^ f) → ∑ j : Fin (n + 1), (((co (p ^ f) j : ℤ) : ℚ_[l]) / (δ j : ℚ_[l])) •
      ((hop l H Ω (γ j) : Module.End ℚ_[l] (Htot l (sch.obj (H.geomZ Ω)))) * galTotRep l Ω H.q σ⁻¹ ^ (n - j)) = 0)
end UpperTheory.Gal.Mod
end


