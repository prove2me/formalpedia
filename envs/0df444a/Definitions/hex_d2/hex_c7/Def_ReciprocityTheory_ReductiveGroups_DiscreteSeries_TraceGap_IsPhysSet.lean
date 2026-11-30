-- Prove2me | Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:19:00.866031+00:00
-- url     : https://prove2.me/theorems/d2c7ae6d-ed31-53d6-9579-d65c21bf791c
-- title:
--   Is Phys Set
-- statement:
--   Definitions and structural lemmas for Is Phys Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/IsPhysSet.lean

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
def IsPhys (ε : Fin n → Bool) (x : Fin n × Fin n) : Prop := ε x.1 = true ∧ ε x.2 = false
instance (ε : Fin n → Bool) : DecidablePred (IsPhys ε) := fun x =>
  inferInstanceAs (Decidable (ε x.1 = true ∧ ε x.2 = false))
def adMat (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun x y =>
  if IsPhys ε x then (if IsPhys ε y then k x.1 y.1 * star (k x.2 y.2) else 0)
  else if x = y then 1 else 0
def adPhys (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n × Fin n → ℂ) →ₗ[ℂ] (Fin n × Fin n → ℂ) :=
  Matrix.mulVecLin (adMat ε k)
def ff (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) : Fock n →ₐ[ℂ] Fock n :=
  ExteriorAlgebra.map (adPhys ε k)
def cpV (v : Fin n × Fin n → ℂ) : Module.End ℂ (Fock n) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)
def dualV (v : Fin n × Fin n → ℂ) : Module.Dual ℂ (Fin n × Fin n → ℂ) :=
  ∑ x, star (v x) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin n × Fin n => ℂ) x
def cmV (v : Fin n × Fin n → ℂ) : Module.End ℂ (Fock n) :=
  CliffordAlgebra.contractLeft (dualV v)
def ffMat (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Finset (Fin (n * n))) (Finset (Fin (n * n))) ℂ :=
  LinearMap.toMatrix (fockBasis n) (fockBasis n) (ff ε k).toLinearMap
def IsPhysSet (ε : Fin n → Bool) (S : Finset (Fin (n * n))) : Prop :=
  ∀ m ∈ S, IsPhys ε (finProdFinEquiv.symm m)
instance (ε : Fin n → Bool) : DecidablePred (IsPhysSet ε) := fun S =>
  inferInstanceAs (Decidable (∀ m ∈ S, IsPhys ε (finProdFinEquiv.symm m)))
def strPhys (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ S ∈ univ.filter (IsPhysSet ε), (-1 : ℂ) ^ S.card * ffMat ε k S S
def physDet (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.det (fun x y : {x : Fin n × Fin n // IsPhys ε x} =>
    (if x = y then 1 else 0) - k x.1.1 y.1.1 * star (k x.1.2 y.1.2))
def modeChar (ε : Fin n → Bool) (s : Fin n → ℂ) (x : Fin n × Fin n) : ℂ :=
  if IsPhys ε x then s x.1 * star (s x.2) else 1
end ReciprocityTheory.ChartRestriction.DS.TRGap


