-- Prove2me | Definitions.hex_b3.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingRestrictionNatural
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingRestrictionNatural
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:29:59.181239+00:00
-- url     : https://prove2.me/theorems/b3ce46ed-f22d-57b4-9f96-83016896fdcb
-- title:
--   Pairing Restriction Natural
-- statement:
--   Definitions and structural lemmas for Pairing Restriction Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairingRestrictionNatural.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorDirectSumBasisEquivStatement
import Definitions.hex_d6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompatStatement
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
namespace GlobalTheory.CompanionTheory.KunGlue.Glue
variable {K : Type} [Field K]
abbrev Bi (C : Cx.{1} K) (i : ℕ) : Type 1 := Module.Basis.ofVectorSpaceIndex K (C.H i)
abbrev bas (C : Cx.{1} K) (i : ℕ) : Module.Basis (Bi C i) K (C.H i) := Module.Basis.ofVectorSpace K (C.H i)
def rep (C : Cx.{1} K) (i : ℕ) (β : Bi C i) : C.Z i :=
  (Submodule.Quotient.mk_surjective _ (bas C i β)).choose
structure Tup (P : ℕ → Cx.{1} K) (c : ℕ) : Type 1 where
  a : ℕ
  a' : ℕ
  ha : a + a' = c
  i : ℕ
  β : Bi (P a) i
instance (P : ℕ → Cx.{1} K) (c : ℕ) : DecidableEq (Tup P c) := Classical.decEq _
def tupEquiv (P : ℕ → Cx.{1} K) (c n : ℕ) :
    {v : Tup P c × ℕ // v.2 + v.1.i = n} ≃ Σ t : Idx c n, Bi (P t.a) t.i where
  toFun v := ⟨⟨v.1.1.a, v.1.1.i, v.1.1.a', v.1.2, v.1.1.ha, by have := v.2; omega⟩, v.1.1.β⟩
  invFun u := ⟨(⟨u.1.a, u.1.a', u.1.ha, u.1.i, u.2⟩, u.1.j), by have := u.1.h; simp only; omega⟩
  left_inv := by rintro ⟨⟨⟨a, a', ha, i, β⟩, m⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨a, i, a', j, ha, h⟩, β⟩; rfl
def KunC {P Q T : ℕ → Cx.{1} K} (pr : ∀ {a a' c : ℕ}, a + a' = c → CxPairing (P a) (Q a') (T c)) (c n : ℕ) : Prop :=
  ∃ e : (⨁ t : Idx c n, (P t.a).H t.i ⊗[K] (Q t.a').H t.j) ≃ₗ[K] (T c).H n,
    ∀ (t : Idx c n) (x : (P t.a).X t.i) (y : (Q t.a').X t.j) (hx : (P t.a).d t.i x = 0) (hy : (Q t.a').d t.j y = 0)
      (hz : (T c).d n ((pr t.ha).μ t.h x y) = 0),
      e (DirectSum.lof K _ (fun t : Idx c n => (P t.a).H t.i ⊗[K] (Q t.a').H t.j) t ((P t.a).cls x hx ⊗ₜ (Q t.a').cls y hy)) =
        (T c).cls ((pr t.ha).μ t.h x y) hz
def MvC {I : Type 1} [DecidableEq I] (k : I → ℕ) (A : I → Cx.{1} K) (T : Cx.{1} K)
    (g : ∀ (u : I) {m n : ℕ}, m + k u = n → (A u).X m →ₗ[K] T.X n) (n : ℕ) : Prop :=
  ∃ e : (⨁ v : {v : I × ℕ // v.2 + k v.1 = n}, (A v.1.1).H v.1.2) ≃ₗ[K] T.H n,
    ∀ (v : {v : I × ℕ // v.2 + k v.1 = n}) (x : (A v.1.1).X v.1.2) (hx : (A v.1.1).d v.1.2 x = 0)
      (hz : T.d n (g v.1.1 v.2 x) = 0),
      e (DirectSum.lof K _ (fun v : {v : I × ℕ // v.2 + k v.1 = n} => (A v.1.1).H v.1.2) v ((A v.1.1).cls x hx)) =
        T.cls (g v.1.1 v.2 x) hz
def gmap {P Q T : ℕ → Cx.{1} K} (pr : ∀ {a a' c : ℕ}, a + a' = c → CxPairing (P a) (Q a') (T c)) (c : ℕ)
    (u : Tup P c) {m n : ℕ} (h : m + u.i = n) : (Q u.a').X m →ₗ[K] (T c).X n :=
  (pr u.ha).μ (show u.i + m = n by omega) (rep (P u.a) u.i u.β).1
theorem mu_closed {C D E : Cx.{1} K} (p : CxPairing C D E) {i j n : ℕ} (h : i + j = n) (x : C.X i) (y : D.X j)
    (hx : C.d i x = 0) (hy : D.d j y = 0) : E.d n (p.μ h x y) = 0 := by
  rw [p.leib, hx, hy]; simp
def sec (C : Cx.{1} K) (i : ℕ) : C.H i →ₗ[K] C.Z i := (bas C i).constr K (rep C i)
def prodR {C D E : Cx.{1} K} (p : CxPairing C D E) {i j n : ℕ} (h : i + j = n) (y : D.X j) (hy : D.d j y = 0) :
    C.H i →ₗ[K] E.H n :=
  (Submodule.mkQ _ : E.Z n →ₗ[K] E.H n).comp
    (LinearMap.codRestrict (E.Z n)
      (((p.μ h).flip y).comp ((C.Z i).subtype.comp (sec C i)))
      (fun ξ => mu_closed p h _ y (sec C i ξ).2 hy))
end GlobalTheory.CompanionTheory.KunGlue.Glue


