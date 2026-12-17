-- Prove2me | solution 1 for GlobalTheory.ShFam.BdArc.ArcLat.real_basis_of_int_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:11.928964+00:00
-- url     : https://prove2.me/submissions/446376ef-cb7b-41a0-98b8-e2f6bfc1853a

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_f0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousLatticeVectorsAlongArc
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelLatticeRiemannFormOffBoundaryStatement
import Definitions.hex_a1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamilyStatement
import Definitions.hex_78.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPointStatement
import Definitions.hex_a7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCountThroughExponentialLatticeKernelStatement
import Definitions.hex_2a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDifferentiableOnTransfer
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBasisRealBasisOfHolomorphicFamilyStatement
import Definitions.hex_82.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChangeStatement
import Definitions.hex_38.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodLatticeBasisArc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7b.hex_7a.Thm_GlobalTheory_T_latticeBasis_realBasis_of_holomorphic_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc GlobalTheory.ShFam.BdArc.ArcLat
namespace GlobalTheory.ShFam.BdArc.ArcLat
theorem _root_.solution {n g r : ℕ} {B : Set (Fin n → ℂ)} {K : (Fin n → ℂ) → Set (Fin g → ℂ)}
    (hK : IsLatFam B K) {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B) (hsp : Submodule.span ℝ (K b₀) = ⊤)
    {lam : Fin r → Fin g → ℂ} (hli : LinearIndependent ℤ lam)
    (hiff : ∀ w, w ∈ K b₀ ↔ ∃ k : Fin r → ℤ, w = ∑ j, k j • lam j) :
    LinearIndependent ℝ lam ∧ Submodule.span ℝ (Set.range lam) = ⊤ :=
  GlobalTheory.T.latticeBasis_realBasis_of_holomorphic_family n g r B K b₀ lam hK hb₀ hsp hli hiff
end GlobalTheory.ShFam.BdArc.ArcLat
