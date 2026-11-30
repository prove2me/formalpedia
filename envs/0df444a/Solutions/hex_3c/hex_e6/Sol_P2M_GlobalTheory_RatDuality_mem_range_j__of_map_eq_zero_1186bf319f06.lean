-- Prove2me | solution 1 for P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:55.240386+00:00
-- url     : https://prove2.me/submissions/cd345744-abf3-4daf-bdaa-0905335e797e

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
variable {O G VT VT' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT']
namespace GlobalTheory.RatDuality
theorem _root_.solution (D : LatData O G VT VT') (y : H1 D.ρT')
    (hy : mapH1 D.ρT' D.ρA' D.T'.mkQ (Submodule.continuous_mkQ _) (fun _ _ => rfl) y = 0) :
    y ∈ LinearMap.range D.j' := by
  induction y using Submodule.Quotient.induction_on with
  | H z =>
  have h1 : (Submodule.Quotient.mk
      (cocycles1MapOfEquivariant D.ρT' D.ρA' D.T'.mkQ (Submodule.continuous_mkQ _) (fun _ _ => rfl) z) : H1 D.ρA') = 0 := hy
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨mb, hm⟩ := (mem_coboundaries1 _ _).1 h1
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ mb
  have hmem : ∀ g, z.1 g - (D.ρT' g m - m) ∈ D.T' := fun g => by
    have e : (Submodule.Quotient.mk (z.1 g) : VT' ⧸ D.T') =
        Submodule.Quotient.mk (D.ρT' g m - m) := hm g
    exact (Submodule.Quotient.eq _).1 e
  have hcont : Continuous fun g => z.1 g - (D.ρT' g m - m) :=
    z.2.1.sub ((D.contT'.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  let t : Z1 D.ρTl' := ⟨fun g => ⟨_, hmem g⟩, hcont.subtype_mk _, fun g h => by
    apply Subtype.ext
    show z.1 (g * h) - (D.ρT' (g * h) m - m) =
      (z.1 g - (D.ρT' g m - m)) + D.ρT' g (z.1 h - (D.ρT' h m - m))
    rw [z.2.2, map_mul, Module.End.mul_apply, map_sub, map_sub]
    abel⟩
  refine ⟨Submodule.Quotient.mk t, ?_⟩
  show (Submodule.Quotient.mk
    (cocycles1MapOfEquivariant D.ρTl' D.ρT' D.T'.subtype continuous_subtype_val (fun _ _ => rfl) t) : H1 D.ρT') =
      Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  refine (mem_coboundaries1 _ _).2 ⟨-m, fun g => ?_⟩
  show (z.1 g - (D.ρT' g m - m)) - z.1 g = D.ρT' g (-m) - -m
  rw [map_neg]
  abel
end GlobalTheory.RatDuality
