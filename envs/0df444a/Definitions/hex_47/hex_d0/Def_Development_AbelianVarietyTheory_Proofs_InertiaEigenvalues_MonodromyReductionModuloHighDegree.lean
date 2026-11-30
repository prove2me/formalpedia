-- Prove2me | Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:53:53.736256+00:00
-- url     : https://prove2.me/theorems/47d02ad5-f4fb-4ffd-b8c8-1abf036d5949
-- title:
--   Monodromy Reduction Modulo High Degree
-- statement:
--   Definitions and structural lemmas for Monodromy Reduction Modulo High Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
section Top
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
variable [NeZero e]
end Top
section TopConn
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]
end TopConn
section Proj
variable [Fact l.Prime]
end Proj
section Iso
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
local instance _p2m_local_instance_17695aa011_300 : Fintype (rootsOfUnity e K) := Fintype.ofFinite _
variable (l a) in

def isoCoef (c : ZMod e) (ζ : rootsOfUnity e K) : ZMod a → K⟦X⟧ :=
  fun τ => C ((e : K)⁻¹ * (TameGal.inertia ζ⁻¹ : TameGal K l e a).root τ ^ c.val)
def isoProj {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) : Vec K a ι →ₗ[K] Vec K a ι where
  toFun v := ∑ ζ : rootsOfUnity e K, isoCoef l a c ζ • Δ.act (TameGal.inertia ζ) v
  map_add' v w := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    funext τ
    simp only [Pi.smul_apply', Pi.smul_apply]
    exact smul_comm _ _ _
end Iso
section IsoStable
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
local instance _p2m_local_instance_17695aa011_404 : Fintype (rootsOfUnity e K) := Fintype.ofFinite _
end IsoStable
section Main
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
end Main
end GlobalTheory.NModHigh


