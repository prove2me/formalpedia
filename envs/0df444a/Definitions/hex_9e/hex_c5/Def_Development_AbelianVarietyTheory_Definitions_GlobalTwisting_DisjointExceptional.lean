-- Prove2me | Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:11:02.28473+00:00
-- url     : https://prove2.me/theorems/9ec51c82-eeee-4f00-a85c-88cb9eafb742
-- title:
--   Disjoint Exceptional
-- statement:
--   Definitions and structural lemmas for Disjoint Exceptional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointExceptional.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_de.hex_92.Thm_GlobalTheory_EX_HostVal_QS_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
structure Pt (C : FC) : Type 1 where
  D : D7
  L : SizeData₂ D
  gatT : GatTies D
  ta : TiesAt C L gatT
  xa : ExtraAt C L gatT ta.Gx ta.Gy
abbrev PtProp : Type 1 :=
  ∀ (D : D7) (L : SizeData₂ D) (gatT : GatTies D) (Gx : G.Inst D L) (Gy : G.LatInst D) (K : G.Consts) (X : DivX D) (cX : ExtraC),
    Extra D L gatT Gx Gy K X cX → Prop
def Pt.Has {C : FC} (p : Pt C) (Q : PtProp) : Prop :=
  Q p.D p.L p.gatT p.ta.Gx p.ta.Gy C.GK p.xa.X C.cX p.xa.ex
def classOf (Q : PtProp) : FamClass := fun Fm =>
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x),
    Q (Fm.D x i) (Fm.L x i) (Fm.gatT x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK (Fm.X x i) Fm.cX (Fm.ex x hx i)
def Pt.Chosen {C : FC} (p : Pt C) (C5 c6 Cb Cdg : ℝ) : Prop :=
  ThickSetLowerBound p.L ∧ ChBad_at p.ta.Gx Cb ∧ ChQD_at p.D p.L.sc.x p.L.sc.eps C5 ∧ ChThin_at p.D p.L.sc.x p.L.sc.eps c6 ∧
    ChProviso_at p.L 3 ∧ p.L.TuGe ∧
    (∀ u, Real.log ((p.D.mem u).A.T : ℝ) ≤ C.CTu * p.D.R.m * p.L.sc.L) ∧ FactDGam p.D Cdg
def Pt.Same {C : FC} (p p' : Pt C) : Prop :=
  p.D.R = p'.D.R ∧ p.D.host.TT.image Formalism.HC.Frame.A.val = p'.D.host.TT.image Formalism.HC.Frame.A.val ∧ p.D.host.T2 = p'.D.host.T2 ∧
  p.D.host.q = p'.D.host.q ∧ p.D.host.d = p'.D.host.d ∧ p.D.host.g = p'.D.host.g ∧
  p.D.host.pde = p'.D.host.pde ∧ p.D.host.pde' = p'.D.host.pde' ∧
  p.L.etaSz = p'.L.etaSz ∧ p.L.Sc = p'.L.Sc ∧ (∀ l, (G.hP p.D l).val = (G.hP p'.D l).val) ∧
  (∀ (h t : G.HH p.D) (h' t' : G.HH p'.D), h.val = h'.val → t.val = t'.val → (p.ta.Gx.bs h t).val = (p'.ta.Gx.bs h' t').val) ∧
  (∀ j (t : G.HH p.D) (t' : G.HH p'.D), t.val = t'.val → p.ta.Gx.off j (false, t) = p'.ta.Gx.off j (false, t')) ∧
  p.ta.Gx.kapI = p'.ta.Gx.kapI ∧ p.ta.Gx.ep = p'.ta.Gx.ep ∧
  (∀ (t : p.D.host.TT) (t' : p'.D.host.TT), (t : p.D.R.A).val = (t' : p'.D.R.A).val →
    p.L.aT t = p'.L.aT t' ∧ p.L.bT t = p'.L.bT t') ∧
  p.D.host.QS = p'.D.host.QS ∧ artNum p.D.host.toHostRaw = artNum p'.D.host.toHostRaw ∧ p.D.host.rdE = p'.D.host.rdE
structure Kit (C : FC) (cD ch : ℝ) (s : Scale) : Type 1 where
  Ix : Type
  ne : Nonempty Ix
  pt : Ix → Pt C
  sc_eq : ∀ i, (pt i).L.sc = s
  val : ∀ i, Val C cD ch (pt i).L
  arith : ∀ i, HostArith (pt i).D.host
  same : ∀ i i', (pt i).Same (pt i')
  W : Type
  eW : ∀ i, (pt i).D.what₂.Word ≃ W
  eW_code : ∀ i i' u u', eW i u = eW i' u' → wordBits (pt i).D u = wordBits (pt i').D u'
  cover : ∀ i0 (u0 : ℕ), u0 < (pt i0).D.R.n → ∃ i, (pt i).D.host.u0.val = u0
def KitExW (la : ℝ) (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → ∃ (CT2 C8 : ℝ) (K0 : TransportedAlt), 1 ≤ C8 ∧
    ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2,
      ∃ C5 c6 Cb Cdg x0 : ℝ, 0 < C5 ∧ 0 < c6 ∧ 0 < Cb ∧ ∃ S : Scales la, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → S.Mem s →
        ∃ k : Kit C cD ch s, ∀ i, (k.pt i).Has Q ∧ (k.pt i).Chosen C5 c6 Cb Cdg
def KitEx (Q : PtProp) : Prop := ∃ la : ℝ, 1 < la ∧ KitExW la Q
def PtProp.and (Q Q' : PtProp) : PtProp := fun D L gatT Gx Gy K X cX ex =>
  Q D L gatT Gx Gy K X cX ex ∧ Q' D L gatT Gx Gy K X cX ex
def BoxesW (D : D7) (s : Scale) : Prop := ∃ Y : ℝ, PairWin s Y ∧ Boxes_at D Y s.eps ∧ GlobalTheoryTheory.BoxE D Y s.eps
def QDRowsW (D : D7) (s : Scale) : Prop := ∃ Y : ℝ, PairWin s Y ∧ QDRows_at D Y s.eps
def BoxesWF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ Y : ℝ, (x ^ (1 / Fm.J) ≤ Y ∧ Y ≤ x) ∧
    Boxes_at (Fm.D x i) Y eps ∧ GlobalTheoryTheory.BoxE (Fm.D x i) Y eps
def QDRowsWF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ Y : ℝ, (x ^ (1 / Fm.J) ≤ Y ∧ Y ≤ x) ∧ QDRows_at (Fm.D x i) Y eps
def ReqPt : PtProp := fun D L _ Gx _ K _ _ _ =>
  AuxBlock8.admW D L Gx K ∧ BoxesW D L.sc ∧ QDRowsW D L.sc
def PrimePt : PtProp := fun D L _ _ _ _ _ _ _ =>
  4 * D.host.Lw * D.host.T2.card ≤ D.R.n0 ∧
  (∀ i, ∃ π : 𝓞 D.host.E, (π : D.host.E) ∈ D.host.K ∧ (π : D.host.E) * D.host.conj (π : D.host.E) = (D.host.g i : D.host.E) ∧
    (π - 1) ∈ Ideal.span {((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E)}) ∧
  (D.host.pde % Nat.lcm 15 (D.host.QS * D.host.q * D.host.d) = 1 ∧ D.host.pde' % Nat.lcm 15 (D.host.QS * D.host.q * D.host.d) = 1) ∧
  ∃ q0 ∈ D.host.levelPrimes, q0.Prime ∧ q0 % (D.host.QS * D.host.q * D.host.d) = 1 ∧ Real.log q0 ≤ L.sc.L ∧ (q0 : ℝ) < L.sc.X' ∧
    q0 ≠ D.host.pde ∧ q0 ≠ D.host.pde' ∧ ∀ i, q0 ≠ D.host.g i
def TwPt : PtProp := fun D _ _ _ _ _ _ _ ex => LocalQuadraticParts.TWAt D ex.nch ex.xd
def AllReq : PtProp := ReqPt.and (PrimePt.and TwPt)
def ExFull (Q : PtProp) : Prop := KitEx (Q.and AllReq)
example {eps : ℝ} (Fm : FamP eps) : classOf (fun _ _ _ _ _ _ _ _ _ => True) Fm := fun _ _ _ => trivial
example {eps : ℝ} (Fm : FamP eps) : ¬ classOf (fun _ _ _ _ _ _ _ _ _ => False) Fm := fun h => by
  obtain ⟨x, -, hx, -, ⟨i⟩⟩ := Fm.toFamCore.exists_pt 0
  exact h x hx i
example {C : FC} {cD ch : ℝ} {s : Scale} (k : Kit C cD ch s) :
    ∃ i i' : k.Ix, (k.pt i).D.host.u0.val ≠ (k.pt i').D.host.u0.val := by
  obtain ⟨i0⟩ := k.ne
  have h2 : 1 < (k.pt i0).D.R.n := by
    have h1 : 1 < 2 ^ ((k.pt i0).D.R.e + 2) := Nat.one_lt_two_pow (by omega)
    have h3 := (h1.trans_le (Nat.le_of_dvd (k.pt i0).D.host.QS_pos (k.pt i0).D.host.tower_dvd)).trans_le (k.pt i0).D.host.QS_le
    by_contra hn
    have h4 : (k.pt i0).D.R.n ^ 2 ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    omega
  obtain ⟨i, hi⟩ := k.cover i0 0 (by omega)
  obtain ⟨i', hi'⟩ := k.cover i0 1 h2
  exact ⟨i, i', by omega⟩
end GlobalTheory.EX
end


