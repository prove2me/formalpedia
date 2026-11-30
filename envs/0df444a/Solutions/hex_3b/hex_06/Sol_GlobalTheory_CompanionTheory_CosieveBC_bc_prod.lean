-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.bc_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:16.083272+00:00
-- url     : https://prove2.me/submissions/717ead5f-eb2d-4953-a9bc-fdc0c949de99

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
import Theorems.hex_80.hex_61.Thm_GlobalTheory_CompanionTheory_CosieveBC_bc_ses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
namespace GlobalTheory.CompanionTheory.CosieveBC
theorem _root_.solution [Fintype ι] [DecidableEq ι] [∀ i, Module.Flat R (N i)] {K L : ι → Cx.{w} R} {K' L' : Cx.{w'} R'}
    (φ : ∀ i, N i → Cx.Hom (K i) K' σ) (ψ : ∀ i, N i → Cx.Hom (L i) L' σ) (hφ : Lin φ) (hψ : Lin ψ)
    (tφ : BC φ) (tψ : BC ψ) : BC fun i n => prodHom (φ i n) (ψ i n) := by
  have lP : Lin fun i n => prodHom (φ i n) (ψ i n) :=
    ⟨fun i n n' k x => Prod.ext (hφ.1 i n n' k x.1) (hψ.1 i n n' k x.2),
      fun i r n k x => Prod.ext (hφ.2 i r n k x.1) (hψ.2 i r n k x.2)⟩
  refine (bc_ses (fun i => inlHom (K i) (L i)) (fun i => sndHom (K i) (L i)) (inlHom K' L') (sndHom K' L')
    ?_ ?_ ?_ ?_ ?_ ?_ φ (fun i n => prodHom (φ i n) (ψ i n)) ψ hφ lP hψ ?_ ?_).2 tφ tψ
  · exact fun i n => LinearMap.inl_injective
  · exact fun i n y => ⟨fun hy => ⟨y.1, Prod.ext rfl hy.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · exact fun i n => LinearMap.snd_surjective
  · exact fun n => LinearMap.inl_injective
  · exact fun n y => ⟨fun hy => ⟨y.1, Prod.ext rfl hy.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · exact fun n => LinearMap.snd_surjective
  · exact fun i m k x => Prod.ext rfl (map_zero _)
  · exact fun i m k x => rfl
end GlobalTheory.CompanionTheory.CosieveBC
