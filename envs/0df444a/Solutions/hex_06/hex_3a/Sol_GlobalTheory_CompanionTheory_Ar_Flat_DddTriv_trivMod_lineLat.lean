-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.trivMod_lineLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:17.473985+00:00
-- url     : https://prove2.me/submissions/59681c3e-23df-46ec-8aaa-464506333314

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_final_field
import Theorems.hex_ab.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_exists_loc
import Theorems.hex_14.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_mem_a
import Theorems.hex_ed.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_mem_b
import Theorems.hex_8e.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_unit
import Theorems.hex_31.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_compare
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_isLocalRing_regAt
import Theorems.hex_61.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_gen_of_isVB_one
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_4a.hex_2c.Thm_GlobalTheory_T_wedge_line_lattice_vector_bundle
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (A B : Lat ξ E) (p q : ℕ) (V V' : Submodule Ω E) (a : ⋀[Ω]^p E) (b : ⋀[Ω]^q E) (ϖ : Ω), IsCptGen ξ → ϖ ≠ 0 → (∀ x, ϖ ∈ regAt ξ x) → A.IsVB p V → B.IsVB q V' → a ≠ 0 → b ≠ 0 → (∃ x f, IsCoeffAt A B p q a b x f) → ExactModLat A B ϖ (p + q) → TrivMod (lineLat A B p q a b) ϖ := by
  intro X Ω _ ξ E _ _ A B p q V V' a b ϖ _ h0 hϖ hA hB ha hb ⟨x₀, f, hf⟩ ⟨J, J', hE⟩
  obtain ⟨hL, hGen, hFr⟩ := GlobalTheory.T.wedge_line_lattice_vector_bundle X Ω ξ E A B p q V V' Set.univ a b hA hB ha hb ⟨x₀, trivial, f, hf⟩
  have hcoef : ∀ x : Cpt ξ, ∃ α₀ β₀ : Ω, A.wedge p x = Submodule.span (regAt ξ x) {α₀ • a} ∧
      B.wedge q x = Submodule.span (regAt ξ x) {β₀ • b} := by
    intro x
    obtain ⟨e, he, h1, -⟩ := exists_gen_of_isVB_one (L := lineLat A B p q a b) hL x
    obtain ⟨-, α₀, β₀, -, -, h2, h3, -⟩ := (hGen x trivial e).1 ⟨he, h1⟩
    exact ⟨α₀, β₀, h2, h3⟩
  have H : ∀ x : Cpt ξ, ∃ (v : Fin p → E) (w : Fin q → E) (T : Matrix (Fin (p + q)) (Fin q) Ω) (U : X.Opens) (α β : Ω),
      ¬ unitAt ξ x ϖ → x.1 ∈ U ∧ (∀ y : Cpt ξ, y.1 ∈ U → ¬ unitAt ξ y ϖ → Loc A B ϖ J J' x v w T y) ∧
        exteriorPower.ιMulti Ω p v = α • a ∧ exteriorPower.ιMulti Ω q w = β • b := by
    intro x
    by_cases hx : unitAt ξ x ϖ
    · exact ⟨0, 0, 0, ⊤, 0, 0, fun h => absurd hx h⟩
    obtain ⟨U₀, hU₀, H₀⟩ := hE x hx
    obtain ⟨v, w, T, U, hU, hl⟩ := exists_loc hA hB hx hU₀ H₀
    have hxx := hl x hU hx
    obtain ⟨α₀, β₀, h2, h3⟩ := hcoef x
    have m1 : exteriorPower.ιMulti Ω p v ∈ A.wedge p x :=
      Submodule.subset_span ⟨v, fun i => hxx.mem_a i, rfl⟩
    have m2 : exteriorPower.ιMulti Ω q w ∈ B.wedge q x :=
      Submodule.subset_span ⟨w, fun i => hxx.mem_b i, rfl⟩
    rw [h2] at m1
    rw [h3] at m2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 m1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 m2
    refine ⟨v, w, T, U, (r : Ω) * α₀, (s : Ω) * β₀, fun _ => ⟨hU, hl, ?_, ?_⟩⟩
    · rw [← hr, mul_smul]; rfl
    · rw [← hs, mul_smul]; rfl
  choose v w T U α β hD using H
  refine ⟨fun x => (α x / β x) / frameDet (Mat (J x) (v x)) (T x), fun x hx => ⟨U x, (hD x hx).1, fun y hy hy' => ?_⟩⟩
  haveI := EigSplit.isLocalRing_regAt y
  have Lx := (hD x hx).2.1 y hy hy'
  have Ly := (hD y hy').2.1 y (hD y hy').1 hy'
  have gx := hFr y trivial (v x) (w x) (α x) (β x) Lx.fa Lx.fb (hD x hx).2.2.1 (hD x hx).2.2.2
  have gy := hFr y trivial (v y) (w y) (α y) (β y) Ly.fa Ly.fb (hD y hy').2.2.1 (hD y hy').2.2.2
  obtain ⟨m, n, c, hc, e1, e2, e3⟩ := Lx.compare Ly h0 (hϖ y) hy'
  have hαy : α y ≠ 0 := fun h => gy.1 (by simp [h])
  have hβx : β x ≠ 0 := fun h => gx.1 (by simp [h])
  have f1 : α x = m * α y := by
    rw [(hD x hx).2.2.1, (hD y hy').2.2.1, smul_smul] at e1
    exact smul_left_injective Ω ha e1
  have f2 : β y = n * β x := by
    rw [(hD x hx).2.2.2, (hD y hy').2.2.2, smul_smul] at e2
    exact smul_left_injective Ω hb e2
  exact final_field (hϖ y) hy' gy.1 gx.2 gx.1 (Lx.unit h0 (hϖ y) hy') (Ly.unit h0 (hϖ y) hy') hc e3 f1 f2
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
