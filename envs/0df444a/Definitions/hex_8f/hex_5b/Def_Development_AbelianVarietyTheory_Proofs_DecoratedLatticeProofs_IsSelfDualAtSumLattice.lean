-- Prove2me | Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:47:34.812687+00:00
-- url     : https://prove2.me/theorems/8f5b29e9-e966-523a-892c-0352af2cc766
-- title:
--   Is Self Dual At Sum Lattice
-- statement:
--   Definitions and structural lemmas for Is Self Dual At Sum Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSch.Inhab
variable {D : D7}
section Generic
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}
def frameCols (s : A) (x y : Matrix n k A) (z : Matrix n m A) : Matrix n ((k ⊕ m) ⊕ k) A :=
  fromCols (fromCols (s • (x + y)) z) (s • (x - y))
def frameRows (u : A) (x y : Matrix k n A) (z : Matrix m n A) : Matrix ((k ⊕ m) ⊕ k) n A :=
  fromRows (fromRows (u • (x + y)) z) (u • (x - y))
variable [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]
end Generic
section Lattice
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
def sumLattice (L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)) : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E) :=
  (stdLattice D.host.E t).comap (d.qX.mulVecLin.restrictScalars _) ⊓ (L'.comap (d.q0.mulVecLin.restrictScalars _) ⊓
    (stdLattice D.host.E t).comap (d.qY.mulVecLin.restrictScalars _))
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
end Lattice
section Frame
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable (c : Mx D T'.rank T'.rank)
end Frame
end GlobalTheory.RegSch.Inhab


