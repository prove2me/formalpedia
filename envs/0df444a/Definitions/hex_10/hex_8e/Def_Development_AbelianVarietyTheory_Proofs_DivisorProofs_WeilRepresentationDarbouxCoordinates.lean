-- Prove2me | Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:00:48.012161+00:00
-- url     : https://prove2.me/theorems/108e6857-4bd3-50f0-aed2-faa6865da320
-- title:
--   Weil Representation Darboux Coordinates
-- statement:
--   Definitions and structural lemmas for Weil Representation Darboux Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxCoordinates.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.ArchTransportDir
section Mixed
variable (F : Type) [Field F] [NumberField F]
def eInf : AF F := (1, 0)
def rInf (t : ℝ) : AF F := ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ t), 0)
variable {F} {κ : Type} [Fintype κ]
def archParts (y : (κ → AF F) × (κ → AF F)) :
    (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F) :=
  (GlobalTheory.WeilL2Words.archPart F y.1, GlobalTheory.WeilL2Words.archPart F y.2)
local notation "toM" => InfiniteAdeleRing.ringEquiv_mixedSpace F
end Mixed
section Lin
variable {S R' : Type} [CommRing S] [CommRing R'] [Algebra S R'] {α β : Type} [Fintype α] [Fintype β]
def mulMulT (P : Matrix α α R') (Q : Matrix β β R') : Matrix α β R' →ₗ[S] Matrix α β R' where
  toFun x := P * x * Qᵀ
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
end Lin
end GlobalTheory.ArchTransportDir
end


