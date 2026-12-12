-- Prove2me | solution 1 for SP4Compression.nullHomotopic_sphereMap_extends_to_disk
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T09:56:31.98323+00:00
-- url     : https://prove2.me/submissions/5c214db2-956c-4518-b3cd-3d6a7ae3d7a7

import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

open Set Filter Topology

universe v

-- Radial cone construction for the point-set-topology core of
-- `SP4Compression.cellCompressible_sphereFillable`.  The origin is glued in by
-- a generalized tube lemma on the compact top face `{1} × S^{n-1}`.
theorem solution (Y : Type v) [TopologicalSpace Y] :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      (∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z))) →
      ∃ e : C(OAI.UniversalFInfinity.Cellular.Disk n, Y),
        ∀ x, e (OAI.UniversalFInfinity.Cellular.boundary n x) = a x := by
  classical
  intro n a hnull
  rcases hnull with ⟨z, ⟨⟨H⟩⟩⟩
  let D : Set (Fin n → ℝ) := OAI.UniversalFInfinity.Cellular.Disk n
  let S : Set (Fin n → ℝ) := OAI.UniversalFInfinity.Cellular.Sphere n
  let ρ : D → unitInterval := fun x =>
    ⟨1 - ‖(x : Fin n → ℝ)‖, by
      constructor
      · have hxle : ‖(x : Fin n → ℝ)‖ ≤ 1 := by
          exact mem_closedBall_zero_iff.mp x.2
        linarith
      · exact sub_le_self 1 (norm_nonneg _)⟩
  have hmem_dir : ∀ (x : D), (x : Fin n → ℝ) ≠ 0 →
      (‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ) : Fin n → ℝ) ∈ S := by
    intro x hx
    change (‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ) : Fin n → ℝ) ∈
      OAI.UniversalFInfinity.Cellular.Sphere n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (by simpa [norm_eq_zero] using hx)
  let E : D → Y := fun x =>
    if hx : (x : Fin n → ℝ) = 0 then z
    else H (ρ x, (⟨‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ), hmem_dir x hx⟩ : S))
  have hρ_cont : Continuous ρ := by
    apply Continuous.subtype_mk
    exact continuous_const.sub
      (continuous_norm.comp (continuous_subtype_val : Continuous (fun x : D => (x : Fin n → ℝ))))
  have hE_cont : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : (x : Fin n → ℝ) = 0
    · -- continuity at the origin: patch the radial cone to the constant z
      let x0 : D := ⟨0, by simp [D]⟩
      have hx_eq : x = x0 := Subtype.ext hx0
      subst x
      have hx0sub : x0 = 0 := by
        apply Subtype.ext
        simpa using hx0
      have hEx0 : E x0 = z := by simp [E, hx0sub]
      rw [ContinuousAt, hEx0]
      rw [Filter.tendsto_def]
      intro U hU
      rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀open, hzU₀⟩
      let K : Set (unitInterval × S) := ({1} : Set unitInterval) ×ˢ (Set.univ : Set S)
      have hnopen : IsOpen ((H : C(unitInterval × S, Y)) ⁻¹' U₀) :=
        hU₀open.preimage H.continuous
      have hKsub : K ⊆ (H : C(unitInterval × S, Y)) ⁻¹' U₀ := by
        rintro ⟨t, s⟩ hp
        have ht : t = 1 := hp.1
        subst t
        have hHp : H (1, s) = z := by simpa using H.apply_one s
        simpa [hHp] using hzU₀
      rcases generalized_tube_lemma (isCompact_singleton (x := (1 : unitInterval)))
          (isCompact_univ : IsCompact (Set.univ : Set S)) hnopen hKsub with
        ⟨u, v, huopen, hvopen, h1u, huniv, huv⟩
      have hρev : ∀ᶠ y in 𝓝 x0, ρ y ∈ u := by
        have hρ_at : Filter.Tendsto ρ (𝓝 x0) (𝓝 (ρ x0)) := hρ_cont.continuousAt
        have hρx0 : ρ x0 = (1 : unitInterval) := by
          apply Subtype.ext
          simp [ρ, x0]
        have hu_nhds : u ∈ 𝓝 (ρ x0) := by
          simpa [hρx0] using huopen.mem_nhds (h1u rfl)
        exact hρ_at hu_nhds
      filter_upwards [hρev] with y hyρ
      by_cases hy0 : (y : Fin n → ℝ) = 0
      · have hy0' : y = 0 := by
          apply Subtype.ext
          simpa using hy0
        simpa [E, hy0'] using hU₀U hzU₀
      · have hy0' : y ≠ 0 := by
          intro hy
          apply hy0
          simpa [hy]
        have hpair : (ρ y, (⟨‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ), hmem_dir y hy0⟩ : S)) ∈ u ×ˢ v :=
          ⟨hyρ, huniv trivial⟩
        have hHy : H (ρ y, (⟨‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ), hmem_dir y hy0⟩ : S)) ∈ U₀ :=
          huv hpair
        have hEy : E y = H (ρ y, (⟨‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ), hmem_dir y hy0⟩ : S)) := by
          simp [E, hy0']
        exact hU₀U (by simpa [hEy] using hHy)
    · -- away from the origin: the radial cone is a composition of continuous maps
      let s0 : S := ⟨‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ), hmem_dir x hx0⟩
      let dirX : D → S := fun y => if hy : (y : Fin n → ℝ) = 0 then s0
        else ⟨‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ), hmem_dir y hy⟩
      have hne_open : IsOpen {y : D | (y : Fin n → ℝ) ≠ 0} := by
        exact (isOpen_ne : IsOpen {v : Fin n → ℝ | v ≠ 0}).preimage
          (continuous_subtype_val : Continuous (fun y : D => (y : Fin n → ℝ)))
      have hxmem : x ∈ {y : D | (y : Fin n → ℝ) ≠ 0} := by simpa using hx0
      have hne_ev : ∀ᶠ y : D in 𝓝 x, (y : Fin n → ℝ) ≠ 0 := hne_open.eventually_mem hxmem
      have hnorm_cont : ContinuousAt (fun y : D => ‖(y : Fin n → ℝ)‖) x :=
        (continuous_norm.comp (continuous_subtype_val : Continuous (fun y : D => (y : Fin n → ℝ)))).continuousAt
      have hrfun_cont : ContinuousAt
          (fun y : D => (‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ) : Fin n → ℝ)) x := by
        exact (hnorm_cont.inv₀ (by simpa [norm_eq_zero] using hx0)).smul
          (continuous_subtype_val : Continuous (fun y : D => (y : Fin n → ℝ))).continuousAt
      have hdir_cont : ContinuousAt dirX x := by
        rw [ContinuousAt, tendsto_subtype_rng]
        have hval_cont : ContinuousAt (fun y : D => (dirX y : Fin n → ℝ)) x := by
          refine hrfun_cont.congr_of_eventuallyEq ?_
          filter_upwards [hne_ev] with y hy
          have hy' : y ≠ 0 := by
            intro h
            apply hy
            simpa [h]
          simp [dirX, hy']
        simpa [ContinuousAt, dirX, s0] using hval_cont
      have hpair_cont : ContinuousAt (fun y : D => (ρ y, dirX y)) x :=
        hρ_cont.continuousAt.prodMk hdir_cont
      have hHcont : ContinuousAt (fun y : D => H (ρ y, dirX y)) x :=
        H.continuous.continuousAt.comp hpair_cont
      refine hHcont.congr_of_eventuallyEq ?_
      filter_upwards [hne_ev] with y hy
      have hy' : y ≠ 0 := by
        intro h
        apply hy
        simpa [h]
      simp [E, dirX, hy']
  refine ⟨⟨E, hE_cont⟩, ?_⟩
  intro x
  have hxnorm : ‖(x : Fin n → ℝ)‖ = 1 := by
    simpa [S, mem_sphere_zero_iff_norm] using x.2
  have hxne : (x : Fin n → ℝ) ≠ 0 := by
    intro hx
    have : ‖(x : Fin n → ℝ)‖ = 0 := by simpa [hx]
    linarith
  have hρ0 : ρ (OAI.UniversalFInfinity.Cellular.boundary n x) = (0 : unitInterval) := by
    apply Subtype.ext
    simp [ρ, OAI.UniversalFInfinity.Cellular.boundary, hxnorm]
  have hxneB : ((OAI.UniversalFInfinity.Cellular.boundary n x : D) : Fin n → ℝ) ≠ 0 := by
    simpa [OAI.UniversalFInfinity.Cellular.boundary] using hxne
  have hdirx : (⟨‖((OAI.UniversalFInfinity.Cellular.boundary n x : D) : Fin n → ℝ)‖⁻¹ •
        ((OAI.UniversalFInfinity.Cellular.boundary n x : D) : Fin n → ℝ),
      hmem_dir (OAI.UniversalFInfinity.Cellular.boundary n x) hxneB⟩ : S) = x := by
    apply Subtype.ext
    simp [OAI.UniversalFInfinity.Cellular.boundary, hxnorm]
  have hxneB' : (OAI.UniversalFInfinity.Cellular.boundary n x : D) ≠ 0 := by
    intro hb
    apply hxneB
    simpa [hb]
  simp [E, hρ0, hdirx, hxneB', H.apply_zero]
