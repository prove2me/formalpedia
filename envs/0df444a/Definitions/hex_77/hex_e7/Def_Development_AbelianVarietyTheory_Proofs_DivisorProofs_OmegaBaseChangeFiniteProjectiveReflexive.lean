-- Prove2me | Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:40:35.108457+00:00
-- url     : https://prove2.me/theorems/77e76568-bee7-5cc2-a240-99a2194408f2
-- title:
--   Omega Base Change Finite Projective Reflexive
-- statement:
--   Definitions and structural lemmas for Omega Base Change Finite Projective Reflexive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBaseChangeFiniteProjectiveReflexive.lean

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace GlobalTheory
section AdicAux
variable {S : Type*} [CommRing S] (a : S)
end AdicAux
namespace PDivGroup
open PDiv Coalgebra Bialgebra
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (G : PDivGroup p R)
def cotBase (n : ℕ) : Cot R (G.A n) →ₗ[R] Cot R' ((G.baseChange R').A n) :=
  AugCot.mapBase (ε := counitAlgHom R (G.A n)) (ε' := counitAlgHom R' (R' ⊗[R] G.A n))
    (Algebra.TensorProduct.includeRight : G.A n →ₐ[R] R' ⊗[R] G.A n)
    (fun a => (toBaseChange R R' (G.A n)).counit_map a)
theorem cotBase_isBaseChange (n : ℕ) : IsBaseChange R' (G.cotBase (R' := R') n) :=
  AugCot.isBaseChange_mapBase _ _ (TensorProduct.isBaseChange R (G.A n) R')
variable {M : Type} [AddCommGroup M] [Module R M] (c : M →ₗ[R] G.omega)
def omegaToBaseChangeOmega : M →ₗ[R] (G.baseChange R').omega where
  toFun w := (G.toBase R').omega (c w)
  map_add' v w := by rw [map_add, map_add]
  map_smul' r w := by
    rw [map_smul, map_smulₛₗ, RingHom.id_apply, algebraMap_smul]
def omegaBCMap : R' ⊗[R] M →ₗ[R'] (G.baseChange R').omega :=
  LinearMap.liftBaseChange R' (G.omegaToBaseChangeOmega c)
end PDivGroup
end GlobalTheory
namespace GlobalTheory
namespace PDivGroup
open PDiv
end PDivGroup
end GlobalTheory


