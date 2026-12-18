-- Prove2me | solution 1 for GlobalTheory.OmegaHT.exists_primitiveRoot_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:32.202494+00:00
-- url     : https://prove2.me/submissions/0fa852e3-ab74-48f8-864d-2879686fb21a

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_e5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsAlgClosedFractionField
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatement
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_IsBig_of_pow
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_41.hex_33.Thm_GlobalTheory_ShFam_Pad_HTBound_pow_eq_one
import Theorems.hex_2a.hex_44.Thm_GlobalTheory_SplitFinitePart_IsTorsionOver_pow_eq_one
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_14.hex_02.Thm_ReciprocityTheory_PGsh_exists_primitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT
namespace GlobalTheory.OmegaHT
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
    [IsAlgClosed (FractionRing A)] (n : ℕ) (hn : 0 < n) : ∃ ζ : A, IsPrimitiveRoot ζ n := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  haveI : CharZero (FractionRing A) := charZero_of_injective_algebraMap hinj
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (FractionRing A) n
  have hi : IsIntegral A ζ := IsIntegral.of_pow hn (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨z, hζ.of_map_of_injective hinj⟩
end GlobalTheory.OmegaHT
