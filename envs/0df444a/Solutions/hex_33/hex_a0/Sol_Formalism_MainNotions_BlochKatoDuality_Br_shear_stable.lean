-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.shear_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:41.099144+00:00
-- url     : https://prove2.me/submissions/c191a814-1847-4c7d-a10b-5aecae5139bc

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {X U : GRep G Qp LL O} (LT : Lattice (O := O) U.ρ)
    (LY : Lattice (O := O) X.ρ) (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T)) (hφ : IsGMapD LY LT φ)
    (ψ : X.V →ₗ[LL] U.V) (hψ : ∀ y : ↥LY.T, φ y = Submodule.Quotient.mk (ψ y)) :
    ∀ g, ∀ p ∈ shear LY.T LT.T ψ, (prodRep X U).ρ g p ∈ shear LY.T LT.T ψ := by
  rintro g p ⟨hp1, hp2⟩
  refine ⟨LY.stable g _ hp1, ?_⟩
  show U.ρ g p.2 - ψ (X.ρ g p.1) ∈ LT.T
  have e : U.ρ g p.2 - ψ (X.ρ g p.1) = U.ρ g (p.2 - ψ p.1) + (U.ρ g (ψ p.1) - ψ (X.ρ g p.1)) := by
    rw [map_sub]
    abel
  rw [e]
  refine LT.T.add_mem (LT.stable g _ hp2) ?_
  have h1 := hφ g ⟨p.1, hp1⟩
  rw [hψ, hψ] at h1
  have h2 : repD LT g (Submodule.Quotient.mk (ψ p.1)) = Submodule.Quotient.mk (U.ρ g (ψ p.1)) := rfl
  rw [h2] at h1
  exact (Submodule.Quotient.eq LT.T).mp h1.symm
end Formalism.MainNotions.BlochKatoDuality.Br
