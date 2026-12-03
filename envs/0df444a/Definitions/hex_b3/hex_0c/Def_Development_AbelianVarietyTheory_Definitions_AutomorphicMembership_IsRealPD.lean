-- Prove2me | Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T06:31:40.184931+00:00
-- url     : https://prove2.me/theorems/b30ce191-ef40-57b5-bceb-505c9340e317
-- title:
--   Is Real PD
-- statement:
--   Definitions and structural lemmas for Is Real PD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRealPD.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MemLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
def ringsOf (C : Core l) : LocRings l :=
  letI aU : Algebra ↥(MaximalUnramifiedExtension l) (Per.Bcris l) := C.u.toAlgebra
  letI aQ : Algebra ℚ_[l] (Per.Bcris l) := (C.u.comp (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l))).toAlgebra
  letI aO : Algebra (Om l) (Per.BdR l) := ((algebraMap (Per.BdRp l) (Per.BdR l)).comp C.o).toAlgebra
  letI aQ' : Algebra ℚ_[l] (Per.BdR l) :=
    (((algebraMap (Per.BdRp l) (Per.BdR l)).comp C.o).comp (algebraMap ℚ_[l] (Om l))).toAlgebra
  { B := Per.Bcris l
    BdR := Per.BdR l
    aQB := aQ
    aUB := aU
    tUB := IsScalarTower.of_algebraMap_eq fun _ => rfl
    aOdR := aO
    aQdR := aQ'
    tQdR := IsScalarTower.of_algebraMap_eq fun _ => rfl }
def eB (C : Core l) : (ringsOf C).B ≃+* Per.Bcris l := RingEquiv.refl (Per.Bcris l)
def eD (C : Core l) : (ringsOf C).BdR ≃+* Per.BdR l := RingEquiv.refl (Per.BdR l)
structure IsRealPD (C : Core l) (K : FinExt l)
    (PD : WeaklyAdmissibleFiltrations.PeriodData ↥(GK K) ℚ_[l] ↥(K0 K) ↥K.1 (ringsOf C).B (ringsOf C).BdR) : Prop where
  p : PD.p = l
  actB : ∀ g b, eB C (PD.actB g b) = Per.σB (g : GQ l) (eB C b)
  actdR : ∀ g b, eD C (PD.actdR g b) = Per.σD (g : GQ l) (eD C b)
  φ : ∀ b, eB C (PD.φ b) = Per.φB l (eB C b)
  ι : ∀ b, eD C (PD.ι b) = C.ι (eB C b)
  t : eB C PD.t = algebraMap (Per.Acris l) (Per.Bcris l) C.t
  χ : ∀ g, ((PD.χ g : ℚ_[l]ˣ) : ℚ_[l]) = ((C.χ (g : GQ l) : ℤ_[l]) : ℚ_[l])
  fil : ∀ a x, x ∈ PD.Fil a ↔ eD C x ∈ Per.FilD l a
  σ : ∀ (x : ↥(K0 K)) (c : ↥(MaximalUnramifiedExtension l)), (c : Om l) = (x : Om l) →
    ((PD.σ x : ↥(K0 K)) : Om l) = ((C.σ c : ↥(MaximalUnramifiedExtension l)) : Om l)
end GlobalTheory.MemLoc


