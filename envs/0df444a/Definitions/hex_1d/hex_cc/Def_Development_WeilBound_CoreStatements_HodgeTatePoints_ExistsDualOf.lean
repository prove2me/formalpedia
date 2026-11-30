-- Prove2me | Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:52.689014+00:00
-- url     : https://prove2.me/theorems/1dccaadc-ffb2-5fce-b5be-a83c5ff49854
-- title:
--   Exists Dual Of
-- statement:
--   Definitions and structural lemmas for Exists Dual Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
namespace PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def cz : (Fin n → 𝓞 E) →+ (Ix E n → ℤ) where
  toFun x m := (RingOfIntegers.basis E).repr (x m.1) m.2
  map_zero' := by ext m; simp
  map_add' x y := by ext m; simp
def co (p : ℕ) : (Fin n → 𝓞 E) →+ (Ix E n → ZMod p) where
  toFun x m := ((cz x m : ℤ) : ZMod p)
  map_zero' := by ext m; simp
  map_add' x y := by ext m; simp
def mkH (p : ℕ) : (Fin n → 𝓞 E) →+ TestPt.NAdd E n p where
  toFun := mkN p
  map_zero' := by ext i; simp [mkN]
  map_add' x y := by ext i; simp [mkN]
variable {R : Type} [CommRing R]
def Pm (n : ℕ) (σ : 𝓞 E →+* R) : Matrix (Fin n) (Ix E n) R :=
  fun i m => if m.1 = i then σ (RingOfIntegers.basis E m.2) else 0
def Jm (n : ℕ) (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R) : Matrix (Ix E n) (Fin n) R :=
  fun m i => if m.1 = i then s m.2 else 0
def IsDualOf (σ : 𝓞 E →+* R) (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R) : Prop :=
  ∑ k, s k * σ (RingOfIntegers.basis E k) = 1 ∧
    ∀ a l, σ a * s l = ∑ k, (((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E k) l : ℤ) : R) * s k
variable {σ : 𝓞 E →+* R} {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R}
def Ma (R : Type) [CommRing R] (n : ℕ) (a : 𝓞 E) : Matrix (Ix E n) (Ix E n) R :=
  fun m m' => (cz (a • dl m') m : R)
variable {C : Type} [Field C] [Algebra R C]
end PositivityTheory.HtPt.Sgp


