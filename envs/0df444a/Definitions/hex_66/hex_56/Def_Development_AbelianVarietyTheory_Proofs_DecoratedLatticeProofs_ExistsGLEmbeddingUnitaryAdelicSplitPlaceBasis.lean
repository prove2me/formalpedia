-- Prove2me | Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T20:54:43.834837+00:00
-- url     : https://prove2.me/theorems/665649ef-6d9f-534e-a124-3e40f9f6a978
-- title:
--   Exists GLEmbedding Unitary Adelic Split Place Basis
-- statement:
--   Definitions and structural lemmas for Exists GLEmbedding Unitary Adelic Split Place Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GlEmbed
section Alg
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A)
end Alg
end GlobalTheory.GlEmbed
namespace GlobalTheory.GlEmbed
section Phi
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)
def phi (G Gi : Matrix m m k) : Matrix m m A :=
  G.map sec + Formalism.UG.cT c (J * Gi.map sec * Ji) + (1 - e - c e) • (1 : Matrix m m A)
variable (he : e * e = e) (hef : e * c e = 0) (pr_sec : ∀ a, pr (sec a) = a) (sec_pr : ∀ x, sec (pr x) = e * x)
include he hef pr_sec sec_pr
end Phi
end GlobalTheory.GlEmbed
namespace GlobalTheory.GlEmbed
variable {D : D7}
end GlobalTheory.GlEmbed


