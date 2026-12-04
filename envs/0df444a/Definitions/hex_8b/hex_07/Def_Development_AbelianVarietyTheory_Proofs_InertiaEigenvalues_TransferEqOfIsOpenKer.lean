-- Prove2me | Definitions.hex_8b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferEqOfIsOpenKer
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferEqOfIsOpenKer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:30:37.521614+00:00
-- url     : https://prove2.me/theorems/8b073812-f754-5aad-8b90-e484729d0af7
-- title:
--   Transfer Eq Of Is Open Ker
-- statement:
--   Definitions and structural lemmas for Transfer Eq Of Is Open Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TransferEqOfIsOpenKer.lean

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_8a.hex_bd.Thm_UpperTheory_V_Base_range_galEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal
noncomputable section
namespace GlobalTheory.ArtinTransfer
open scoped Pointwise
open UpperTheory.V.Base (galOf galEmb galEmbTop range_galEmb galEmb_mem)
open Formalism.L2.Host (IsUnitAt IsUnifAt aboveF)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap finiteCompletionMap infiniteAdeleMap)
section Group
variable {Γ B : Type} [Group Γ] [CommGroup B] {H : Subgroup Γ} [H.FiniteIndex] (φ : H →* B)
end Group
section Places
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
variable [Algebra K L] [IsScalarTower K L Ω]
end Places
section Ideles
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
def compAt (v : HeightOneSpectrum (𝓞 K)) : AdeleRing (𝓞 K) K →* v.adicCompletion K where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
def infPart : AdeleRing (𝓞 K) K →* InfiniteAdeleRing K where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl
end Ideles
section Artin
variable {K L Ω B : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [CommGroup B]
variable [Algebra K L]
omit [Algebra K L] in
variable (K L Ω) in

def overL : galOf K L Ω →* G L Ω where
  toFun s := AlgEquiv.ofRingEquiv (f := s.1.toRingEquiv) s.2
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl
variable [IsScalarTower K L Ω] [IsAlgClosure K Ω] [IsAlgClosure L Ω]
end Artin
end GlobalTheory.ArtinTransfer
end


