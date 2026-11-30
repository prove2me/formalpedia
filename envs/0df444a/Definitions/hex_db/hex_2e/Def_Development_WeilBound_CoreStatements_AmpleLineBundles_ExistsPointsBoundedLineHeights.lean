-- Prove2me | Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:47:07.710672+00:00
-- url     : https://prove2.me/theorems/db2e921b-2106-5236-8ed4-99b81fe5aebe
-- title:
--   Exists Points Bounded Line Heights
-- statement:
--   Definitions and structural lemmas for Exists Points Bounded Line Heights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
namespace CoverDenseAlt.Dense0
open GroundTheory.Heights₂.Heights (Coord Cone blockIdx ArithVariety BlockNonzero coordField coordVec evalCone coordDeg)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
  (e : ∀ k, ι k ≃ Fin (n k + 1))
def E : (Σ k, ι k) ≃ Coord n := Equiv.sigmaCongrRight e
def φ : MRing ι ≃+* MvPolynomial (Coord n) ℤ := (renameEquiv ℤ (E e)).toRingEquiv
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)] in
theorem φ_apply (f : MRing ι) : φ e f = rename (E e) f := rfl
omit [Fintype K] [DecidableEq K] in
theorem homog_rename {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    IsMultiHomog (ι := blockIdx n) (φ e f) a := by
  classical
  intro m hm k
  rw [φ_apply, support_rename_of_injective (E e).injective] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  rw [← hf m₀ hm₀ k]
  refine (Fintype.sum_equiv (e k) _ _ fun i => ?_).symm
  exact (Finsupp.mapDomain_apply (E e).injective m₀ ⟨k, i⟩).symm
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)] in
theorem mem_map_iff (P : Ideal (MRing ι)) (f : MRing ι) : φ e f ∈ P.map (φ e) ↔ f ∈ P :=
  Ideal.apply_mem_of_equiv_iff
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)] in
theorem horiz {P : Ideal (MRing ι)} (hP : IsHorizontal P) (a : ℤ)
    (ha : (C a : MvPolynomial (Coord n) ℤ) ∈ P.map (φ e)) : a = 0 := by
  have h1 : φ e (C a) = C a := rename_C (E e) a
  rw [← h1, mem_map_iff] at ha
  have h : a ∈ P.comap (C : ℤ →+* MRing ι) := Ideal.mem_comap.mpr ha
  rw [hP] at h
  exact Ideal.mem_bot.mp h
def var {P : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P d) : ArithVariety n where
  ideal := P.map (φ e)
  isPrime := by
    have := hP.2.1.1
    exact Ideal.map_isPrime_of_equiv (φ e)
  homogeneous f hf m := by
    refine GroundTheory.Heights₂.Heights.CurveIsOrbit.component_mem ?_ hf m
    obtain ⟨S, hS, rfl⟩ := hP.2.1.2.1
    refine ⟨φ e '' S, ?_, Ideal.map_span _ _⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := hS g hg
    exact ⟨a, homog_rename e ha⟩
  relevant k := by
    obtain ⟨i, hi⟩ := hP.2.1.2.2 k
    refine ⟨e k i, fun h => hi ?_⟩
    have h1 : φ e (X ⟨k, i⟩) = X ⟨k, e k i⟩ := by
      rw [φ_apply, rename_X]
      rfl
    rw [← h1] at h
    exact (mem_map_iff e P _).mp h
  horizontal a ha := horiz e hP.2.2.1 a ha
def back {F : Type} (z : Cone n F) : (Σ k, ι k) → F := fun p => z p.1 (e p.1 p.2)
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)] in
theorem back_nonzero {F : Type} [Zero F] {z : Cone n F} (hz : BlockNonzero z) (k : K) :
    ∃ i, back e z ⟨k, i⟩ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hz k)
  refine ⟨(e k).symm i, ?_⟩
  simpa [back] using hi
def line (A : HermLine ι) (hA : IsSmoothHerm A) : GroundTheory.Heights₂.Heights.HermLine n where
  deg := A.a
  metric z := A.h (back e z)
  metric_pos z hz := A.pos _ (back_nonzero e hz)
  metric_smul c z hc _ := A.smul c (back e z) hc
  metric_smooth := by
    have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Cone n ℂ => back e z) :=
      contDiff_pi.2 fun p => contDiff_pi.1 (contDiff_pi.1 contDiff_id p.1) (e p.1 p.2)
    exact ContDiffOn.comp hA hu.contDiffOn fun z hz => back_nonzero e hz
end CoverDenseAlt.Dense0


