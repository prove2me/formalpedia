-- Prove2me | Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:50:02.023354+00:00
-- url     : https://prove2.me/theorems/d1be8f07-5974-4388-8671-f06f2753e779
-- title:
--   Eq Zero Of Smul Eq Zero
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Smul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EqZeroOfSmulEqZero.lean

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
def SecMod (_p : Y ⟶ Sp R) (M : LB Y) : Type := M.Sec
variable {p : Y ⟶ Sp R} {M : LB Y}
theorem SecMod.ext {s t : SecMod p M} (h : ∀ i, LB.Sec.f s i = LB.Sec.f t i) : s = t := by
  obtain ⟨f, hf⟩ := s
  obtain ⟨g, hg⟩ := t
  obtain rfl : f = g := funext h
  rfl
def constHom (p : Y ⟶ Sp R) (U : Y.Opens) : R →+* Γ(Y, U) :=
  (p.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
theorem constHom_apply (U : Y.Opens) (a : R) : constHom p U a = constFn p U a := rfl
theorem res_constFn {U V : Y.Opens} (h : V ≤ U) (a : R) :
    (Y.presheaf.map (homOfLE h).op).hom (constFn p U a) = constFn p V a := by
  have e : p.appLE ⊤ U (fun _ _ => trivial) ≫ Y.presheaf.map (homOfLE h).op = p.appLE ⊤ V (fun _ _ => trivial) :=
    Scheme.Hom.appLE_map p _ _
  exact congrArg (fun φ => CommRingCat.Hom.hom φ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a)) e
instance : Add (SecMod p M) where
  add s t := ⟨fun i => LB.Sec.f s i + LB.Sec.f t i, fun i j => by
    rw [map_add, map_add, LB.Sec.compat s, LB.Sec.compat t, mul_add]⟩
instance : Zero (SecMod p M) where
  zero := ⟨fun _ => 0, fun _ _ => by rw [map_zero, map_zero, MulZeroClass.mul_zero]⟩
instance : Neg (SecMod p M) where
  neg s := ⟨fun i => - LB.Sec.f s i, fun i j => by rw [map_neg, map_neg, LB.Sec.compat s, mul_neg]⟩
instance : AddCommGroup (SecMod p M) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := SecMod.ext fun i => _root_.add_assoc _ _ _
  zero_add a := SecMod.ext fun i => zero_add _
  add_zero a := SecMod.ext fun i => add_zero _
  neg_add_cancel a := SecMod.ext fun i => neg_add_cancel _
  add_comm a b := SecMod.ext fun i => add_comm _ _
instance : Module R (SecMod p M) where
  smul a s := ⟨fun i => constFn p _ a * LB.Sec.f s i, fun i j => by
    rw [map_mul, map_mul, res_constFn, res_constFn, LB.Sec.compat s, mul_left_comm]⟩
  one_smul s := SecMod.ext fun i => by
    show constFn p _ 1 * _ = _
    rw [← constHom_apply, map_one, _root_.one_mul]
  mul_smul a b s := SecMod.ext fun i => by
    show constFn p _ (a * b) * _ = constFn p _ a * (constFn p _ b * _)
    rw [← constHom_apply, ← constHom_apply, ← constHom_apply, map_mul, _root_.mul_assoc]
  smul_zero a := SecMod.ext fun i => MulZeroClass.mul_zero _
  smul_add a s t := SecMod.ext fun i => mul_add _ _ _
  add_smul a b s := SecMod.ext fun i => by
    show constFn p _ (a + b) * _ = constFn p _ a * _ + constFn p _ b * _
    rw [← constHom_apply, ← constHom_apply, ← constHom_apply, map_add, add_mul]
  zero_smul s := SecMod.ext fun i => by
    show constFn p _ 0 * _ = 0
    rw [← constHom_apply, map_zero, MulZeroClass.zero_mul]
end GlobalTheory.CompanionTheory.Ar.Sl.KeyGen


