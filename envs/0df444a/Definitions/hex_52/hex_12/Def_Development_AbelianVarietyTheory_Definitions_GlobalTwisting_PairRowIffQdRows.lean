-- Prove2me | Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:22:05.651611+00:00
-- url     : https://prove2.me/theorems/521258e4-cb29-446d-b0f7-cdf00f9a758d
-- title:
--   Pair Row Iff Qd Rows
-- statement:
--   Definitions and structural lemmas for Pair Row Iff Qd Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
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
def Std (C : FC) : Prop :=
  C.Fixed ∧ C.Cc = 2 ∧ C.P.CLw = 11 * 405 ∧ C.P.Cj0 = 405 ∧ C.P.cw = 9 / 10 ∧ C.P.CYL = 9 ∧ C.P.CccK = 1 ∧
    C.T.Cp = 1 ∧ C.T.eP = 12 ∧ C.T.cTO = 377 ∧ C.CTu = 25 ∧ C.P.CetaF = 6 ∧ 1 ≤ C.P.Cpde ∧ 1000 ≤ C.T.CP ∧
    (∀ c ∈ C.cMid C.P.CF, 1 ≤ c) ∧ ∀ c ∈ C.cLast, 1 ≤ c
def TOv (s : Scale) : ℕ := ⌈s.x ^ (377 : ℝ)⌉₊
def nWv (R : Ranks) (s : Scale) : ℕ :=
  8 * ⌈10 * (R.r : ℝ) * ((R.f : ℝ) + (R.f : ℝ) ^ 2 * ((R.k : ℝ) - 1) ^ 3 * s.L ^ 2 / R.m) / 8⌉₊
def h0v (s : Scale) (ch : ℝ) : ℕ := 2 * ⌈s.x ^ ch⌉₊
def Delv (s : Scale) (cD : ℝ) : ℕ := ⌈s.x ^ cD⌉₊
def Lwv (s : Scale) : ℕ := 10 * ⌈(405 : ℝ) * Real.log s.x⌉₊ + 2 * ⌈30 / s.eps⌉₊ + 22
def RankVal (s : Scale) (R : Ranks) : Prop :=
  (s.x ^ (2 + 8 * s.eps) ≤ (R.n : ℝ) ∧ (R.n : ℝ) ≤ 2 * s.x ^ (2 + 8 * s.eps)) ∧
  (Real.sqrt (s.x * s.delta1) ≤ (R.m : ℝ) ∧ (R.m : ℝ) ≤ 2 * Real.sqrt (s.x * s.delta1)) ∧
  (s.x ^ (9 / 2 + 10 * s.eps) ≤ (R.k : ℝ) ∧ (R.k : ℝ) ≤ 2 * s.x ^ (9 / 2 + 10 * s.eps)) ∧
  R.r + R.t = 8 * R.f * R.r + 4 + TOv s * nWv R s
namespace RankVal
variable {s : Scale} {R : Ranks}
end RankVal
def PairWin (s : Scale) (Y : ℝ) : Prop := s.x ^ (1 / s.J) ≤ Y ∧ Y ≤ s.x
def PairRow (Y eps : ℝ) {R : Ranks} (H : Host R) : Prop :=
  H.q.Prime ∧ H.q % 8 = 3 ∧ Real.sqrt (GlobalTheoryTheory.X1 Y eps) < H.q ∧ (H.q : ℝ) ≤ GlobalTheoryTheory.X1 Y eps ∧
  H.d.Prime ∧ H.d % 16 = 7 ∧ Real.sqrt (GlobalTheoryTheory.X2 Y eps) < H.d ∧ (H.d : ℝ) ≤ GlobalTheoryTheory.X2 Y eps ∧
  GlobalTheoryTheory.kronSym (-(H.d : ℤ)) H.q = 1 ∧
  (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Y ^ (eps / 5) → GlobalTheoryTheory.kronSym (-(H.d : ℤ)) p = 1) ∧
  Real.log (H.QS * H.q * H.d) ≤ 2 * Y ^ (eps / 5) * Real.log Y ^ 2
def HostConst (s : Scale) (C8 : ℝ) {R : Ranks} (H : Host R) : Prop :=
  s.J ≤ C8 ∧ (R.o : ℝ) ≤ C8 ∧ (H.QS : ℝ) ≤ C8 * R.n
def HostVal (s : Scale) (C8 : ℝ) {R : Ranks} (H : Host R) : Prop :=
  (∃ Y : ℝ, PairWin s Y ∧ PairRow Y s.eps H) ∧
  (s.delta1 * R.n / 2 ≤ (H.TT.card : ℝ) ∧ (H.TT.card : ℝ) ≤ 2 * s.delta1 * R.n) ∧
  s.x ^ (-s.eps) * R.n ≤ (H.T2.card : ℝ) ∧
  ((H.pde : ℝ) ≤ ((H.QS : ℝ) * H.q * H.d) ^ C8 ∧ (H.pde' : ℝ) ≤ ((H.QS : ℝ) * H.q * H.d) ^ C8) ∧
  (∀ i, ((R.k : ℝ) * s.b) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ 2 * ((R.k : ℝ) * s.b) ^ 8) ∧
  H.Lw = Lwv s ∧ H.ccK = ⊤ ∧ ⌊s.x ^ (s.ez / 5)⌋₊ ≤ H.splitBound ∧ HostConst s C8 H
def HostArith {R : Ranks} (H : Host R) : Prop :=
  (∀ i, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E)) ∧
  (∀ i, H.g i % (H.QS * H.q * H.d) = 1) ∧
  ((Ideal.primesOver (Ideal.span {(H.pde : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E ∧
    (Ideal.primesOver (Ideal.span {(H.pde' : ℤ)}) (𝓞 H.E)).ncard = Module.finrank ℚ H.E) ∧
  ∀ p ∈ H.levelPrimes, H.cls p = .splitK
def HCVal (s : Scale) (cD ch : ℝ) {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau]
    (eTau : Tau → R.GG) (hc : Tau → HCParam R) (bT : H.TT → ℤ) : Prop :=
  (∀ τ (i : Fin (R.k - 1)), (hc τ).v i = ((R.k - 2 - i.1 : ℕ) : ℚ) * (4 * (Delv s cD : ℚ))) ∧
  (∀ τ (hk : 0 < R.k), eTau τ ∉ H.topPlaces →
    (hc τ).u ⟨0, hk⟩ = ((R.k - 2 : ℕ) : ℚ) * (4 * (Delv s cD : ℚ)) + (R.k : ℚ) * (4 * (Delv s cD : ℚ)) + 1 / 2 ∧
    (hc τ).u ⟨R.k - 1, by omega⟩ = -1 / 2) ∧
  (∃ b1 : Tau → ℤ,
    (∀ τ (j : Fin R.m), (hc τ).b j = (b1 τ : ℚ) + (j.1 : ℚ) * (h0v s ch : ℚ) ∧
      (hc τ).e j = (hc τ).b j + (h0v s ch : ℚ) / 2) ∧
    (∀ τ (t : H.TT), eTau τ = R.tau1 t → b1 τ = bT t + ⌊s.b' / s.x⌋) ∧
    (∀ τ, eTau τ ∈ H.thickPlaces → ⌈s.b⌉ ≤ b1 τ ∧ b1 τ < ⌈s.b⌉ + (NumberField.Units.torsionOrder H.E : ℤ)) ∧
    (∀ τ, H.IsThin (eTau τ) → b1 τ = ⌈s.w'' R.n⌉)) ∧
  ∀ j : Fin R.m, UpperTheory.MUQ (fun τ => H.emb (eTau τ)) (fun τ => (hc τ).e j)
structure Val (C : FC) (cD ch : ℝ) {D : D7} (L : SizeData₂ D) : Prop where
  ranks : RankVal L.sc D.R
  host : HostVal L.sc C.P.Cpde D.host
  hc : HCVal L.sc cD ch D.host (fun τ => (D.eTau τ : D.R.GG)) D.hc L.bT
  dlog : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps
  Del_eq : D.s.Del = (Delv L.sc cD : ℚ)
  eta_eq : L.etaSz = (D.R.m : ℝ) * (h0v L.sc ch : ℝ)
  La_eq : L.LaG = G.La C.GK L.sc
  bT_le : ∀ t, (L.bT t : ℝ) ≤ L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.delta1 * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / (D.R.k : ℝ)
  logFiveDepth_eq : L.j0 = ⌈Real.logb 5 ((D.R.n : ℝ) * D.R.N D.R.m / D.R.m)⌉₊
  Ct_eq : L.Ct = C.Ct
  Cc_eq : L.Cc = C.Cc
  CGam_eq : L.CGam = C.CGam
  secondConstant_eq : D.host.CT2 = C.CT2
  words : Fintype.card D.what₂.Word = ⌈3 * GamL L ^ 2 * L.sc.x ^ C.P.CF⌉₊
  etaF_eq : D.div.etaF = 6 * L.sc.x ^ (-C.P.CF)
def SzRow (P : FC → ∀ D : D7, SizeData₂ D → Prop) : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∀ C : FC, Std C → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
    ∀ (D : D7) (L : SizeData₂ D), L.sc.eps = eps → x0 ≤ L.sc.x → Val C cD ch L → P C D L
namespace HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}
end HostVal
end GlobalTheory.EX
end


