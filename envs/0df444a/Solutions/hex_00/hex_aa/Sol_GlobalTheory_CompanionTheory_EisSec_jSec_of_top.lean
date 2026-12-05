-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.jSec_of_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:59.202932+00:00
-- url     : https://prove2.me/submissions/8ae351e9-c316-4756-8313-7b6260424669

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_26.hex_3c.Thm_GlobalTheory_CompanionTheory_EisSec_cont_pm
import Theorems.hex_74.hex_3c.Thm_GlobalTheory_CompanionTheory_EisSec_cont_qm
import Theorems.hex_4f.hex_0e.Thm_GlobalTheory_CompanionTheory_EisSec_dg_tri
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_CompanionTheory_EisSec_ent
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_CompanionTheory_EisSec_fixes
import Theorems.hex_7d.hex_07.Thm_GlobalTheory_CompanionTheory_EisSec_j_sec
import Theorems.hex_9f.hex_ce.Thm_GlobalTheory_CompanionTheory_EisSec_tri_cont
import Theorems.hex_48.hex_c4.Thm_GlobalTheory_CompanionTheory_EisSec_tri_det
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_CompanionTheory_EisSec_tri_mem_k
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_CompanionTheory_EisSec_unit_tri
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
section Main
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}
theorem exists_cov (hg : A.Good) (hb : Base A ε ν r δ α ω) {i : ι} (hi : ∀ x, x = i) (p : A.uQ ε (Set.univ : Set ι)) :
    ∃ c : cover A ν ι, ((c.1.1 : Rˣ) : R) = pm p (.inr i) (.inr i) ∧ (((c.1.1)⁻¹ : Rˣ) : R) = qm p (.inr i) (.inr i) ∧
      ((c.1.2 : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs p i)) (r (ys p i δ)) ∧
      (((c.1.2)⁻¹ : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs' p i)) (r (ys' p i δ)) := by
  obtain ⟨e21, f21, d1, d2, u1, u2⟩ := ent hi p
  obtain ⟨n1, n2, n3, n4⟩ := fixes hg hb hi p
  have hxx : xs p i * xs' p i = 1 := by
    simp only [xs, xs']; linear_combination (pm p (.inr i) (.inr i) * qm p (.inr i) (.inr i)) * d1 + d2
  have h1 : r (xs p i) * r (xs' p i) = 1 := hb.inj (by rw [map_mul, n1, n2, hxx, map_one])
  have h2 : r (xs p i) * r (ys' p i δ) + r (ys p i δ) = 0 :=
    hb.inj (by
      rw [map_add, map_mul, n1, n3, n4, map_zero]
      simp only [ys']
      linear_combination (-(ys p i δ)) * hxx)
  let a : Rˣ := ⟨pm p (.inr i) (.inr i), qm p (.inr i) (.inr i), d2, by rw [mul_comm]; exact d2⟩
  let h : GL (ι ⊕ ι) 𝔸[F] := triU hi _ _ _ _ h1 h2
  refine ⟨⟨(a, h), ?_⟩, rfl, rfl, rfl, rfl⟩
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  have hdet : ν (Matrix.GeneralLinearGroup.det h : 𝔸[F]ˣ) = xs p i := by
    have : ((Matrix.GeneralLinearGroup.det h : 𝔸[F]ˣ) : 𝔸[F]) = r (xs p i) := tri_det hi _ _
    rw [this, n1]
  show pm p (.inr i) (.inr i) * A.σ (pm p (.inr i) (.inr i)) * ν (Matrix.GeneralLinearGroup.det h : 𝔸[F]ˣ) = 1
  rw [hdet]
  simp only [xs]
  linear_combination (A.σ (pm p (.inr i) (.inr i))) * (pm p (.inl i) (.inl i)) * d2 + u1
end Main
end GlobalTheory.CompanionTheory.EisSec
end
end
section
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
section Main
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}
theorem sec_mem (hg : A.Good) (hb : Base A ε ν r δ α ω) {i : ι} (hi : ∀ x, x = i) {j : cover A ν ι →* A.U ε ι}
    (p : A.uQ ε (Set.univ : Set ι)) (hp : (p : A.U ε ι) ∈ A.uK ε ι) (c : cover A ν ι)
    (h3 : ((c.1.2 : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs p i)) (r (ys p i δ)))
    (h4 : (((c.1.2)⁻¹ : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs' p i)) (r (ys' p i δ)))
    (hjc : j c = p.1) : c ∈ cK α j := by
  obtain ⟨e21, f21, d1, d2, u1, u2⟩ := ent hi p
  obtain ⟨n1, n2, n3, n4⟩ := fixes hg hb hi p
  have hk : p.1.1 ∈ A.kGL (ι ⊕ ι) := Subgroup.mem_subgroupOf.1 hp
  obtain ⟨hO, hU⟩ := hk
  obtain ⟨u, hu, huO, huO', -⟩ := hb.δα
  have hw : (((dU A δ)⁻¹ : Rˣ) : R) * ν α = ((u⁻¹ : Rˣ) : R) := by
    have h1 : (((dU A δ)⁻¹ : Rˣ) : R) * A.i δ = 1 := Units.inv_mul (dU A δ)
    have h2 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
    rw [hu] at h1
    linear_combination ((u⁻¹ : Rˣ) : R) * h1 - ((((dU A δ)⁻¹ : Rˣ) : R) * ν α) * h2
  have hy : ys p i δ * ν α = pm p (.inl i) (.inr i) * (qm p (.inr i) (.inr i) * ((u⁻¹ : Rˣ) : R)) := by
    simp only [ys]
    linear_combination (pm p (.inl i) (.inr i) * qm p (.inr i) (.inr i)) * hw
  have hyO : ys p i δ * ν α ∈ A.O := by
    rw [hy]
    exact A.O.mul_mem (hO _ _).1 (A.O.mul_mem (hO _ _).2 huO')
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · show j c ∈ A.uK ε ι
    rw [hjc]
    exact hp
  · refine Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨(dg ι (α : 𝔸[F]ˣ))⁻¹ * c.1.2 * dg ι (α : 𝔸[F]ˣ), ?_, ?_⟩)
    swap
    · show dg ι (α : 𝔸[F]ˣ) * ((dg ι (α : 𝔸[F]ˣ))⁻¹ * c.1.2 * dg ι (α : 𝔸[F]ˣ)) * (dg ι (α : 𝔸[F]ˣ))⁻¹ = c.1.2
      group
    · have hinv : ((dg ι (α : 𝔸[F]ˣ))⁻¹ * c.1.2 * dg ι (α : 𝔸[F]ˣ))⁻¹ =
          (dg ι (α : 𝔸[F]ˣ))⁻¹ * (c.1.2)⁻¹ * dg ι (α : 𝔸[F]ˣ) := by group
      refine tri_mem_k hi _ (r (xs p i)) (r (ys p i δ) * (α : 𝔸[F]ˣ)) (r (xs' p i)) (r (ys' p i δ) * (α : 𝔸[F]ˣ))
        (dg_tri hi _ _ _ _ h3) (by rw [hinv]; exact dg_tri hi _ _ _ _ h4) ?_ ?_ ?_ ?_ ?_
      · refine (hb.int _).1 ?_
        rw [n1]
        exact A.O.mul_mem (hO _ _).1 (hO _ _).2
      · refine (hb.int _).1 ?_
        rw [map_mul, n3]
        exact hyO
      · refine (hb.int _).1 ?_
        rw [n2]
        exact A.O.mul_mem (hO _ _).1 (hO _ _).2
      · refine (hb.int _).1 ?_
        rw [map_mul, n4]
        have : ys' p i δ * ν α = -(xs' p i * (ys p i δ * ν α)) := by simp only [ys']; ring
        rw [this]
        exact A.O.neg_mem (A.O.mul_mem (A.O.mul_mem (hO _ _).1 (hO _ _).2) hyO)
      · intro v
        obtain ⟨w, hw'⟩ := hb.inf' v
        obtain ⟨t1, t2, t3⟩ := unit_tri hi ((pm p).map (A.φ w)) (hU w) (by simp [e21])
        simp only [Matrix.map_apply] at t1 t2 t3
        have hq : A.φ w (pm p (.inr i) (.inr i)) * A.φ w (qm p (.inr i) (.inr i)) = 1 := by
          rw [← map_mul, d2, map_one]
        have hqs : star (A.φ w (pm p (.inr i) (.inr i))) * star (A.φ w (qm p (.inr i) (.inr i))) = 1 := by
          rw [← star_mul', hq, star_one]
        have hq2 : star (A.φ w (qm p (.inr i) (.inr i))) * A.φ w (qm p (.inr i) (.inr i)) = 1 := by
          linear_combination (-(star (A.φ w (qm p (.inr i) (.inr i))) * A.φ w (qm p (.inr i) (.inr i)))) * t3 +
            (A.φ w (qm p (.inr i) (.inr i)) * A.φ w (pm p (.inr i) (.inr i))) * hqs + hq
        refine ⟨?_, ?_⟩
        · rw [← hw', n1, map_mul, star_mul']
          linear_combination (star (A.φ w (qm p (.inr i) (.inr i))) * A.φ w (qm p (.inr i) (.inr i))) * t1 + hq2
        · rw [← hw', map_mul, n3, hy, map_mul, t2, zero_mul]
end Main
end GlobalTheory.CompanionTheory.EisSec
end
end
section
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
theorem jSec : JSec := by
  intro F E R _ _ _ _ _ _ _ _ _ _ A ε ν r δ α ω ι _ _ i j hg hb hi hj
  choose s h1 h2 h3 h4 using fun p => exists_cov (ι := ι) (ε := ε) hg hb hi p
  have hjs : ∀ p, j (s p) = p := fun p => j_sec hg hb hi hj p (s p) (h1 p) (h3 p)
  refine ⟨s, ?_, hjs, fun p hp => sec_mem hg hb hi p hp (s p) (h3 p) (h4 p) (hjs p)⟩
  have cx : Continuous fun p : A.uQ ε (Set.univ : Set ι) => xs p i := (cont_pm _ _).mul (cont_qm _ _)
  have cx' : Continuous fun p : A.uQ ε (Set.univ : Set ι) => xs' p i := (cont_pm _ _).mul (cont_qm _ _)
  have cy : Continuous fun p : A.uQ ε (Set.univ : Set ι) => ys p i δ :=
    ((cont_pm _ _).mul (cont_qm _ _)).mul continuous_const
  have cy' : Continuous fun p : A.uQ ε (Set.univ : Set ι) => ys' p i δ := (cx'.mul cy).neg
  refine continuous_induced_rng.2 ?_
  show Continuous fun p => ((s p).1.1, (s p).1.2)
  refine Continuous.prodMk (Units.continuous_iff.2 ⟨?_, ?_⟩) (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact (cont_pm _ _).congr fun p => (h1 p).symm
  · exact (cont_qm _ _).congr fun p => (h2 p).symm
  · exact (tri_cont (hb.rcont.comp cx) (hb.rcont.comp cy)).congr fun p => (h3 p).symm
  · exact (tri_cont (hb.rcont.comp cx') (hb.rcont.comp cy')).congr fun p => (h4 p).symm
end GlobalTheory.CompanionTheory.EisSec
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
theorem solution : JTop → JSec := by
  exact fun _ => jSec
