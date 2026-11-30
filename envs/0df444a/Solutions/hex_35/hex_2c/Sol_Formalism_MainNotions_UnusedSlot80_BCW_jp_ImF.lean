-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.jp_ImF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:30.452183+00:00
-- url     : https://prove2.me/submissions/5d009fa0-d38a-4c22-b92e-e0c91e41f8cd

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_0e.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_eq
import Theorems.hex_8b.hex_21.Thm_Formalism_MainNotions_UnusedSlot80_BCW_jp_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' O O' : Type} [Field LL] [Field LL']
    [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    [TopologicalSpace LL] [TopologicalSpace LL'] [IsTopologicalRing LL'] [CommRing O] [IsDomain O]
    [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
    [IsScalarTower O O' LL'] [IsScalarTower O LL LL']
variable (hc : Continuous (algebraMap LL LL')) (hO' : Function.Injective (algebraMap O' LL'))
    {ι : Type} [Fintype ι] (bO : Module.Basis ι O O') (bL : Module.Basis ι LL LL')
    (hb : ∀ i, bL i = algebraMap O' LL' (bO i)) (hlin : ∀ φ : LL' →ₗ[LL] LL, Continuous φ)
include hb hlin
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (c : G → T₂.V) (h : c ∈ F.ImF PD) :
    jp (O' := O') hc hO' T₂ c ∈ (bHom (O' := O') hc hO' F).ImF PD := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.1 hz
  have hm : jv (O' := O') hc hO' T₂ t ∈ (bLoc (O' := O') hc hO' T₂).L.T := by
    show ((1 : LL') ⊗ₜ[LL] t : LL' ⊗[LL] T₂.V) ∈ bT (LL' := LL') (O' := O') T₂.L.T
    exact Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨(bHom (O' := O') hc hO' F).post (jp (O' := O') hc hO' T₁ d),
    Submodule.mem_map_of_mem (jp_mem PD hc hO' T₁ d hd),
    (cob (bLoc (O' := O') hc hO' T₂).ρ).restrictScalars O' (jv (O' := O') hc hO' T₂ t), ⟨_, hm, rfl⟩, ?_⟩
  funext g
  exact jp_eq F.f T₂.ρ g (d g) t
end Formalism.MainNotions.UnusedSlot80.BCW
