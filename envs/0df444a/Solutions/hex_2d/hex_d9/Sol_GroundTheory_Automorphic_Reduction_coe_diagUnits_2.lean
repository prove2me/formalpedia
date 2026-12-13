-- Prove2me | solution 2 for GroundTheory.Automorphic.Reduction.coe_diagUnits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:55.619477+00:00
-- url     : https://prove2.me/submissions/20bfb2dd-0983-4aeb-9f66-cc19f46420cc

import Mathlib
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
variable (n : ℕ)
theorem solution {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    ((diagUnits n d : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = diagonal fun i => (d i : R) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
