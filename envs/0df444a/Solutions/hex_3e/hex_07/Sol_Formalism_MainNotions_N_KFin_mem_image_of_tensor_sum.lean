-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.mem_image_of_tensor_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:42:54.011205+00:00
-- url     : https://prove2.me/submissions/16ea1316-cd04-4e8f-b28e-a26d4e6a6072

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ]
  {L : Type} [AddCommGroup L] [Module O L]
  {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  {M : Type} [AddCommGroup M] [Module O M]
  (ρL : Representation O Γ L) (ρV : Representation O Γ V) (ρM : Representation O Γ M)
  (iL : L →ₗ[O] V) (qV : V →ₗ[O] M) (Zf : Submodule (FractionRing O) (Γ → V))
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (tens : L →ₗ[O] KO O →ₗ[O] M)
    (htens : ∀ v (x : FractionRing O), tens v (Submodule.Quotient.mk x) = qV (x • iL v))
    {ι : Type} [Fintype ι] (κ : ι → Γ → L) (hκ : ∀ a, (fun g => iL (κ a g)) ∈ Zf)
    (z : coZ1s ρM) (x : ι → KO O) (hz : ∀ g, (z : Γ → M) g = ∑ a, tens (κ a g) (x a)) :
    Submodule.mkQ _ z ∈ ImageOfFiniteCocycles ρM qV Zf := by
  choose y hy using fun a => Submodule.Quotient.mk_surjective _ (x a)
  unfold ImageOfFiniteCocycles
  apply Submodule.mem_map_of_mem
  rw [Submodule.mem_comap]
  apply Submodule.mem_sup_left
  rw [Submodule.mem_map]
  refine ⟨∑ a, y a • (fun g => iL (κ a g)), ?_, ?_⟩
  · rw [Submodule.restrictScalars_mem]
    exact Zf.sum_mem (fun a _ => Zf.smul_mem _ (hκ a))
  · funext g
    show qV ((∑ a, y a • (fun g => iL (κ a g))) g) = (z : Γ → M) g
    rw [hz g, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← hy a, htens]
    rfl
end Formalism.MainNotions.N.KFin
