-- Prove2me | Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
-- name    : NRR_EMP_VariableBody_CompactSiteFamily
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:47:00.02822+00:00
-- url     : https://prove2.me/theorems/92efce50-595d-5559-8090-7d7b0aebe052
-- title:
--   Compact Site Family
-- statement:
--   Definitions and structural lemmas for Compact Site Family, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Theorems.hex_ee.hex_5a.Thm_NRR_Config_continuous_pts
import Theorems.hex_d3.hex_8d.Thm_NRR_Geometry_ConvexBody_exists_radius_bound

set_option autoImplicit true
open NRR NRR.Geometry
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
theorem exists_siteRadius
    (sites : SiteFamily X n) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ x : X, ∀ i : Fin n, ‖(sites x).pts i‖ ≤ R := by
  -- By definition of `SiteFamily`, each `sites x` is a `Config n`, so we can apply the continuity of `Config.pts`.
  have h_cont_pts : ∀ i : Fin n, Continuous (fun x : X => ‖(sites x).pts i‖) := by
    intro i
    have h_cont : Continuous (fun x => (sites x).pts i) := by
      exact Continuous.comp ( continuous_apply i ) ( NRR.Config.continuous_pts.comp sites.continuous )
    exact h_cont.norm;
  exact ⟨ ∑ i, ( SupSet.sSup ( Set.range fun x => ‖ ( sites x |> Config.pts ) i‖ ) ), Finset.sum_nonneg fun _ _ => by apply_rules [ Real.sSup_nonneg ] ; rintro - ⟨ x, rfl ⟩ ; positivity, fun x i => by exact le_trans ( by exact le_csSup ( by exact IsCompact.bddAbove ( isCompact_range ( h_cont_pts i ) ) ) ( Set.mem_range_self x ) ) ( Finset.single_le_sum ( fun i _ => by exact ( show 0 ≤ SupSet.sSup ( Set.range fun x => ‖ ( sites x |> Config.pts ) i‖ ) from by apply_rules [ Real.sSup_nonneg ] ; rintro - ⟨ x, rfl ⟩ ; positivity ) ) ( Finset.mem_univ i ) ) ⟩
theorem exists_parentRadius
    (K : Geometry.ConvexBody Plane) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ y ∈ (K : Set Plane), ‖y‖ ≤ R :=
  ConvexBody.exists_radius_bound K
theorem exists_uniformSiteSeparation
    (sites : SiteFamily X n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : X, ∀ i j : Fin n, i ≠ j →
        δ ≤ dist ((sites x).pts i) ((sites x).pts j) := by
  -- Consider the finite index type of ordered distinct pairs `P := {p : Fin n × Fin n // p.1 ≠ p.2}`, a `Fintype`.
  set P := {p : Fin n × Fin n // p.1 ≠ p.2} with hP_def
  have hP_fintype : Fintype P := by
    infer_instance;
  -- For each pair `p = ⟨(i,j), hij⟩ ∈ P`, the map `g p : X → ℝ`, `x ↦ dist ((sites x).pts i) ((sites x).pts j)`, is continuous.
  have h_cont : ∀ p : P, Continuous (fun x : X => dist ((sites x).pts p.val.1) ((sites x).pts p.val.2)) := by
    intro p;
    exact Continuous.dist ( Continuous.comp ( continuous_apply _ ) ( NRR.Config.continuous_pts.comp sites.continuous ) ) ( Continuous.comp ( continuous_apply _ ) ( NRR.Config.continuous_pts.comp sites.continuous ) );
  by_cases hX : Nonempty X;
  · -- For each pair `p = ⟨(i,j), hij⟩ ∈ P`, the map `g p : X → ℝ`, `x ↦ dist ((sites x).pts i) ((sites x).pts j)`, attains a minimum at some `x_p`, with value `m p := dist ((sites x_p).pts i) ((sites x_p).pts j)`.
    obtain ⟨m, hm⟩ : ∃ m : P → ℝ, ∀ p : P, ∃ x_p : X, ∀ x : X, m p ≤ dist ((sites x).pts p.val.1) ((sites x).pts p.val.2) ∧ m p = dist ((sites x_p).pts p.val.1) ((sites x_p).pts p.val.2) := by
      have h_min : ∀ p : P, ∃ x_p : X, ∀ x : X, dist ((sites x_p).pts p.val.1) ((sites x_p).pts p.val.2) ≤ dist ((sites x).pts p.val.1) ((sites x).pts p.val.2) := by
        intro p;
        have := IsCompact.exists_isMinOn ( isCompact_univ ) ⟨ hX.some, Set.mem_univ _ ⟩ ( h_cont p |> Continuous.continuousOn );
        exact ⟨ this.choose, fun x => this.choose_spec.2 ( Set.mem_univ x ) ⟩;
      exact ⟨ fun p => dist ( ( sites ( Classical.choose ( h_min p ) ) ).pts p.val.1 ) ( ( sites ( Classical.choose ( h_min p ) ) ).pts p.val.2 ), fun p => ⟨ Classical.choose ( h_min p ), fun x => ⟨ Classical.choose_spec ( h_min p ) x, rfl ⟩ ⟩ ⟩;
    -- Since `i ≠ j` and `(sites x_p).pts` is injective (`(sites x_p).injective_pts`), the two points are distinct, so `m p > 0` by `dist_pos`.
    have h_pos : ∀ p : P, 0 < m p := by
      intro p
      obtain ⟨x_p, hx_p⟩ := hm p
      have h_dist_pos : 0 < dist ((sites x_p).pts p.val.1) ((sites x_p).pts p.val.2) := by
        exact dist_pos.mpr ( sites x_p |>.injective_pts.ne p.2 )
      exact hx_p x_p |>.2.symm ▸ h_dist_pos;
    -- Set `δ := min over p ∈ P of m p`, e.g. `Finset.univ.inf' (nonempty) m`.
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p : P, δ ≤ m p := by
      by_cases hP_empty : Nonempty P
      · have hne : (Finset.univ.image m).Nonempty :=
          ⟨m hP_empty.some, Finset.mem_image_of_mem m (Finset.mem_univ hP_empty.some)⟩
        refine ⟨Finset.min' (Finset.univ.image m) hne, ?_, fun p => Finset.min'_le _ _ (Finset.mem_image_of_mem m (Finset.mem_univ p))⟩
        have hmem := Finset.min'_mem (Finset.univ.image m) hne
        rcases Finset.mem_image.mp hmem with ⟨p, -, hp⟩
        rw [← hp]
        exact h_pos p
      · exact ⟨1, zero_lt_one, fun p => False.elim (hP_empty ⟨p⟩)⟩
    exact ⟨ δ, hδ.1, fun x i j hij => le_trans ( hδ.2 ⟨ ( i, j ), hij ⟩ ) ( hm ⟨ ( i, j ), hij ⟩ |> Classical.choose_spec |> fun h => h x |> And.left ) ⟩;
  · exact ⟨ 1, zero_lt_one, fun x => False.elim <| hX ⟨ x ⟩ ⟩
noncomputable def siteRadius (sites : SiteFamily X n) : ℝ :=
  (exists_siteRadius sites).choose
noncomputable def parentRadius (K : Geometry.ConvexBody Plane) : ℝ :=
  (exists_parentRadius K).choose
noncomputable def siteSeparation (sites : SiteFamily X n) : ℝ :=
  (exists_uniformSiteSeparation sites).choose
end NRR.EMP.VariableBody


