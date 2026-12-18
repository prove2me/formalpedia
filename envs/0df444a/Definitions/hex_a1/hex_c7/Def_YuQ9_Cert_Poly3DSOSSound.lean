-- Prove2me | Definitions.hex_a1.hex_c7.Def_YuQ9_Cert_Poly3DSOSSound
-- name    : YuQ9_Cert_Poly3DSOSSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:36:16.180488+00:00
-- url     : https://prove2.me/theorems/a1c7fe15-7ce8-58a3-a40f-bed911fb2a3a
-- title:
--   Upstream lift: YuQ9.Cert.Poly3DSOSSound
-- statement:
--   Verbatim lift of the upstream file `YuQ9.Cert.Poly3DSOSSound` from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Polynomial lift of `AccQ0`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_70.hex_da.Def_YuQ9_Cert_Poly3DKronSound

/-!
# `YuQ9.Cert.Poly3DSOSSound`: Soundness of 5-Block Putinar/SOS Evaluators

Proves exact Kronecker evaluation, homogeneity, `L¹` majorant, and real nonnegativity
for the three SOS evaluators in `YuQ9.Cert.Poly3DSOS`:
- `evalQ0List_sound` (block `Q₀`, multiplier `1`, 25 basis terms)
- `evalQsList_sound` (block `Q_s`, multiplier `1 - s^2`, 13 basis terms)
- `evalQ2DList_sound` (blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}`, 10 basis terms)
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial

/-! ## Block `Q₀` Soundness (Multiplier `1`) -/

private lemma polyL1_lin_deg1_mul_sab3 (c a b : ℤ) :
    polyL1 ((C c * SAB3 + C a * V3 + C b * W3) * SAB3 ^ 3) ≤
      81 * (c.natAbs + a.natAbs + b.natAbs) := by
  have h1 : polyL1 (C c * SAB3 + C a * V3 + C b * W3) ≤ 3 * (c.natAbs + a.natAbs + b.natAbs) := by
    have ha := polyL1_add (C c * SAB3 + C a * V3) (C b * W3)
    have hb := polyL1_add (C c * SAB3) (C a * V3)
    have hc := polyL1_C_mul_SAB3 c
    have hd : polyL1 (C a * V3) = a.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    have he : polyL1 (C b * W3) = b.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    omega
  calc polyL1 ((C c * SAB3 + C a * V3 + C b * W3) * SAB3 ^ 3)
      ≤ polyL1 (C c * SAB3 + C a * V3 + C b * W3) * polyL1 (SAB3 ^ 3) := polyL1_mul _ _
    _ ≤ (3 * (c.natAbs + a.natAbs + b.natAbs)) * 27 :=
        Nat.mul_le_mul h1 (polyL1_SAB3_pow 3)
    _ = 81 * (c.natAbs + a.natAbs + b.natAbs) := by ring

private lemma polyL1_q0_p0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℤ) :
    let d1 : P3 := C c1 * W3 + C c2 * V3
    let d2 : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    let d3 : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    let d4 : P3 := C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) +
      C c13 * (V3 ^ 3 * W3) + C c14 * V3 ^ 4
    let p0 : P3 := (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) * SAB3 + d4
    p0.IsHomogeneous 4 ∧
    polyL1 p0 ≤ 81 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs +
      c5.natAbs + c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs + c10.natAbs +
      c11.natAbs + c12.natAbs + c13.natAbs + c14.natAbs) := by
  intro d1 d2 d3 d4 p0
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hW).add (isHomog_C_mul _ hV)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hW 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hV 2))
  have hd3 : d3.IsHomogeneous 3 :=
    (((isHomog_C_mul _ (isHomog_pow hW 3)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 3))
  have hd4 : d4.IsHomogeneous 4 :=
    ((((isHomog_C_mul _ (isHomog_pow hW 4)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 3)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 3).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 4))
  have hh0 : (C c0 * SAB3).IsHomogeneous 1 := isHomog_C_mul _ hS
  have hh1 : (C c0 * SAB3 + d1).IsHomogeneous 1 := hh0.add hd1
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 := (hh1.mul hS).add hd2
  have hh3 : (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3).IsHomogeneous 3 := (hh2.mul hS).add hd3
  refine ⟨(hh3.mul hS).add hd4, ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * W3) (C c2 * V3)
    have h1 : polyL1 (C c1 * W3) = c1.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * V3) = c2.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * W3 ^ 2 + C c4 * (V3 * W3)) (C c5 * V3 ^ 2)
    have h2 := polyL1_add (C c3 * W3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * W3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 0 2
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * V3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 2 0
    omega
  have l_d3 : polyL1 d3 ≤ c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs := by
    dsimp only [d3]
    have h1 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3)) (C c9 * V3 ^ 3)
    have h2 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2)) (C c8 * (V3 ^ 2 * W3))
    have h3 := polyL1_add (C c6 * W3 ^ 3) (C c7 * (V3 * W3 ^ 2))
    have e6 : polyL1 (C c6 * W3 ^ 3) ≤ c6.natAbs := by simpa using polyL1_C_mul_VW c6 0 3
    have e7 : polyL1 (C c7 * (V3 * W3 ^ 2)) ≤ c7.natAbs := by simpa using polyL1_C_mul_VW c7 1 2
    have e8 : polyL1 (C c8 * (V3 ^ 2 * W3)) ≤ c8.natAbs := by simpa using polyL1_C_mul_VW c8 2 1
    have e9 : polyL1 (C c9 * V3 ^ 3) ≤ c9.natAbs := by simpa using polyL1_C_mul_VW c9 3 0
    omega
  have l_d4 : polyL1 d4 ≤ c10.natAbs + c11.natAbs + c12.natAbs + c13.natAbs + c14.natAbs := by
    dsimp only [d4]
    have h1 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) + C c13 * (V3 ^ 3 * W3)) (C c14 * V3 ^ 4)
    have h2 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2)) (C c13 * (V3 ^ 3 * W3))
    have h3 := polyL1_add (C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3)) (C c12 * (V3 ^ 2 * W3 ^ 2))
    have h4 := polyL1_add (C c10 * W3 ^ 4) (C c11 * (V3 * W3 ^ 3))
    have e10 : polyL1 (C c10 * W3 ^ 4) ≤ c10.natAbs := by simpa using polyL1_C_mul_VW c10 0 4
    have e11 : polyL1 (C c11 * (V3 * W3 ^ 3)) ≤ c11.natAbs := by simpa using polyL1_C_mul_VW c11 1 3
    have e12 : polyL1 (C c12 * (V3 ^ 2 * W3 ^ 2)) ≤ c12.natAbs := by simpa using polyL1_C_mul_VW c12 2 2
    have e13 : polyL1 (C c13 * (V3 ^ 3 * W3)) ≤ c13.natAbs := by simpa using polyL1_C_mul_VW c13 3 1
    have e14 : polyL1 (C c14 * V3 ^ 4) ≤ c14.natAbs := by simpa using polyL1_C_mul_VW c14 4 0
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans (Nat.mul_le_mul_left _ polyL1_SAB3)
    omega
  have l3 : polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) ≤
      3 * polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) + polyL1 d3 := by
    have := polyL1_add (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3) d3
    have := (polyL1_mul ((C c0 * SAB3 + d1) * SAB3 + d2) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2)) polyL1_SAB3)
    omega
  have l4 : polyL1 p0 ≤ 3 * polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) + polyL1 d4 := by
    dsimp only [p0]
    have := polyL1_add ((((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) * SAB3) d4
    have := (polyL1_mul (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3)) polyL1_SAB3)
    omega
  omega

/-- Polynomial lift of `AccQ0`. -/
private structure AccQ0P where
  f0   : P3
  f1   : P3
  f2   : P3
  f3   : P3
  f4   : P3
  m3   : P3
  m4   : P3
  m5   : P3
  m6   : P3
  m7   : P3
  m8   : P3
  sc6  : ℤ
  sc7  : ℤ
  sc8  : ℤ
  sc9  : ℤ
  sc10 : ℤ
  sc11 : ℤ
  sc12 : ℤ

private noncomputable def AccQ0P.toVec13P (a : AccQ0P) : Vec13P :=
  ⟨a.f0, a.f1, a.f2, a.f3 + a.m3 * SAB3 ^ 4, a.f4 + a.m4 * SAB3 ^ 4, a.m5 * SAB3 ^ 4,
   a.m6 * SAB3 ^ 4 + C a.sc6 * SAB3 ^ 8, a.m7 * SAB3 ^ 4 + C a.sc7 * SAB3 ^ 8,
   a.m8 * SAB3 ^ 4 + C a.sc8 * SAB3 ^ 8, C a.sc9 * SAB3 ^ 8, C a.sc10 * SAB3 ^ 8,
   C a.sc11 * SAB3 ^ 8, C a.sc12 * SAB3 ^ 8⟩

private def AccQ0Inv (B : ℕ) (acc : AccQ0) (ap : AccQ0P) : Prop :=
  keval B ap.f0 = acc.f0 ∧ keval B ap.f1 = acc.f1 ∧ keval B ap.f2 = acc.f2 ∧
  keval B ap.f3 = acc.f3 ∧ keval B ap.f4 = acc.f4 ∧
  keval B ap.m3 = acc.m3 ∧ keval B ap.m4 = acc.m4 ∧ keval B ap.m5 = acc.m5 ∧
  keval B ap.m6 = acc.m6 ∧ keval B ap.m7 = acc.m7 ∧ keval B ap.m8 = acc.m8 ∧
  ap.sc6 = acc.sc6 ∧ ap.sc7 = acc.sc7 ∧ ap.sc8 = acc.sc8 ∧ ap.sc9 = acc.sc9 ∧
  ap.sc10 = acc.sc10 ∧ ap.sc11 = acc.sc11 ∧ ap.sc12 = acc.sc12 ∧
  ap.f0.IsHomogeneous 8 ∧ ap.f1.IsHomogeneous 8 ∧ ap.f2.IsHomogeneous 8 ∧
  ap.f3.IsHomogeneous 8 ∧ ap.f4.IsHomogeneous 8 ∧
  ap.m3.IsHomogeneous 4 ∧ ap.m4.IsHomogeneous 4 ∧ ap.m5.IsHomogeneous 4 ∧
  ap.m6.IsHomogeneous 4 ∧ ap.m7.IsHomogeneous 4 ∧ ap.m8.IsHomogeneous 4 ∧
  (polyL1 ap.f0 + polyL1 ap.f1 + polyL1 ap.f2 + polyL1 ap.f3 + polyL1 ap.f4 +
    81 * (polyL1 ap.m3 + polyL1 ap.m4 + polyL1 ap.m5 + polyL1 ap.m6 + polyL1 ap.m7 + polyL1 ap.m8) +
    6561 * (ap.sc6.natAbs + ap.sc7.natAbs + ap.sc8.natAbs + ap.sc9.natAbs + ap.sc10.natAbs +
      ap.sc11.natAbs + ap.sc12.natAbs) ≤ 6561 * acc.maj) ∧
  (∀ u v' w s : ℝ, 0 ≤ ap.toVec13P.evalR u v' w s)

private def mkAccQ0Step (acc : AccQ0) (d sTot : ℕ) (p0H p1H p2H k3 k4 k5 k6 : ℤ) : AccQ0 :=
  let dI := Int.ofNat d
  let d2I := Int.add dI dI
  let p00 := Int.mul p0H p0H
  let p01 := Int.mul p0H p1H
  let p02 := Int.mul p0H p2H
  let p11 := Int.mul p1H p1H
  let p12 := Int.mul p1H p2H
  let p22 := Int.mul p2H p2H
  ⟨Int.add acc.f0 (Int.mul dI p00),
   Int.add acc.f1 (Int.mul d2I p01),
   Int.add acc.f2 (Int.mul dI (Int.add (Int.add p02 p02) p11)),
   Int.add acc.f3 (Int.mul d2I p12),
   Int.add acc.f4 (Int.mul dI p22),
   Int.add acc.m3 (Int.mul d2I (Int.mul k3 p0H)),
   Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 p0H) (Int.mul k3 p1H))),
   Int.add acc.m5 (Int.mul d2I (Int.add (Int.add (Int.mul k5 p0H) (Int.mul k4 p1H)) (Int.mul k3 p2H))),
   Int.add acc.m6 (Int.mul d2I (Int.add (Int.add (Int.mul k6 p0H) (Int.mul k5 p1H)) (Int.mul k4 p2H))),
   Int.add acc.m7 (Int.mul d2I (Int.add (Int.mul k6 p1H) (Int.mul k5 p2H))),
   Int.add acc.m8 (Int.mul d2I (Int.mul k6 p2H)),
   Int.add acc.sc6  (Int.mul dI (Int.mul k3 k3)),
   Int.add acc.sc7  (Int.mul d2I (Int.mul k3 k4)),
   Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4))),
   Int.add acc.sc9  (Int.mul d2I (Int.add (Int.mul k3 k6) (Int.mul k4 k5))),
   Int.add acc.sc10 (Int.mul dI (Int.add (Int.mul 2 (Int.mul k4 k6)) (Int.mul k5 k5))),
   Int.add acc.sc11 (Int.mul d2I (Int.mul k5 k6)),
   Int.add acc.sc12 (Int.mul dI (Int.mul k6 k6)),
   Nat.add acc.maj (Nat.mul d (Nat.mul sTot sTot))⟩

private lemma stepQ0_core (B : ℕ) (acc : AccQ0) (ap : AccQ0P) (d sTot : ℕ)
    (p0H p1H p2H k3 k4 k5 k6 : ℤ) (p0P p1P p2P : P3)
    (h : AccQ0Inv B acc ap)
    (hp0H : p0P.IsHomogeneous 4) (hp1H : p1P.IsHomogeneous 4) (hp2H : p2P.IsHomogeneous 4)
    (hkp0 : keval B p0P = p0H) (hkp1 : keval B p1P = p1H) (hkp2 : keval B p2P = p2H)
    (hL_le : polyL1 p0P + polyL1 p1P + polyL1 p2P +
      81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs) ≤ 81 * sTot) :
    ∃ ap' : AccQ0P, AccQ0Inv B (mkAccQ0Step acc d sTot p0H p1H p2H k3 k4 k5 k6) ap' := by
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hm3,hm4,hm5,hm6,hm7,hm8,hs6,hs7,hs8,hs9,hs10,hs11,hs12,
    hgf0,hgf1,hgf2,hgf3,hgf4,hgm3,hgm4,hgm5,hgm6,hgm7,hgm8,hl1,hnn⟩ := h
  set ap' : AccQ0P :=
    ⟨ap.f0 + C (d : ℤ) * (p0P * p0P),
     ap.f1 + C (2 * (d : ℤ)) * (p0P * p1P),
     ap.f2 + C (d : ℤ) * (C 2 * (p0P * p2P) + p1P * p1P),
     ap.f3 + C (2 * (d : ℤ)) * (p1P * p2P),
     ap.f4 + C (d : ℤ) * (p2P * p2P),
     ap.m3 + C (2 * (d : ℤ)) * (C k3 * p0P),
     ap.m4 + C (2 * (d : ℤ)) * (C k4 * p0P + C k3 * p1P),
     ap.m5 + C (2 * (d : ℤ)) * (C k5 * p0P + C k4 * p1P + C k3 * p2P),
     ap.m6 + C (2 * (d : ℤ)) * (C k6 * p0P + C k5 * p1P + C k4 * p2P),
     ap.m7 + C (2 * (d : ℤ)) * (C k6 * p1P + C k5 * p2P),
     ap.m8 + C (2 * (d : ℤ)) * (C k6 * p2P),
     ap.sc6 + (d : ℤ) * (k3 * k3),
     ap.sc7 + (2 * (d : ℤ)) * (k3 * k4),
     ap.sc8 + (d : ℤ) * (2 * (k3 * k5) + k4 * k4),
     ap.sc9 + (2 * (d : ℤ)) * (k3 * k6 + k4 * k5),
     ap.sc10 + (d : ℤ) * (2 * (k4 * k6) + k5 * k5),
     ap.sc11 + (2 * (d : ℤ)) * (k5 * k6),
     ap.sc12 + (d : ℤ) * (k6 * k6)⟩
  refine ⟨ap', ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf0, hkp0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf1, hkp0, hkp1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf2, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf3, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hf4, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm3, hkp0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm4, hkp0, hkp1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm5, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm6, hkp0, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm7, hkp1, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', keval_add, keval_mul, keval_C, hm8, hkp2, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs6, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs7, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs8, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs9, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs10, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQ0Step, ap', hs11, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQ0Step, ap', hs12, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · exact hgf0.add (isHomog_C_mul _ (hp0H.mul hp0H))
  · exact hgf1.add (isHomog_C_mul _ (hp0H.mul hp1H))
  · exact hgf2.add (isHomog_C_mul _ ((isHomog_C_mul _ (hp0H.mul hp2H)).add (hp1H.mul hp1H)))
  · exact hgf3.add (isHomog_C_mul _ (hp1H.mul hp2H))
  · exact hgf4.add (isHomog_C_mul _ (hp2H.mul hp2H))
  · exact hgm3.add (isHomog_C_mul _ (isHomog_C_mul _ hp0H))
  · exact hgm4.add (isHomog_C_mul _ ((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)))
  · exact hgm5.add (isHomog_C_mul _ (((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)).add (isHomog_C_mul _ hp2H)))
  · exact hgm6.add (isHomog_C_mul _ (((isHomog_C_mul _ hp0H).add (isHomog_C_mul _ hp1H)).add (isHomog_C_mul _ hp2H)))
  · exact hgm7.add (isHomog_C_mul _ ((isHomog_C_mul _ hp1H).add (isHomog_C_mul _ hp2H)))
  · exact hgm8.add (isHomog_C_mul _ (isHomog_C_mul _ hp2H))
  · have hda : (d : ℤ).natAbs = d := Int.natAbs_natCast d
    have hd2a : (2 * (d : ℤ)).natAbs = 2 * d := by exact_mod_cast Int.natAbs_natCast (2 * d)
    have h_f0 : polyL1 ap'.f0 ≤ polyL1 ap.f0 + d * (polyL1 p0P * polyL1 p0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f1 : polyL1 ap'.f1 ≤ polyL1 ap.f1 + 2 * d * (polyL1 p0P * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f2 : polyL1 ap'.f2 ≤ polyL1 ap.f2 + d * (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (polyL1_mul _ _)))
      rw [polyL1_C_mul]; exact Nat.mul_le_mul_left 2 (polyL1_mul _ _)
    have h_f3 : polyL1 ap'.f3 ≤ polyL1 ap.f3 + 2 * d * (polyL1 p1P * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_f4 : polyL1 ap'.f4 ≤ polyL1 ap.f4 + d * (polyL1 p2P * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_m3 : polyL1 ap'.m3 ≤ polyL1 ap.m3 + 2 * d * (k3.natAbs * polyL1 p0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_m4 : polyL1 ap'.m4 ≤ polyL1 ap.m4 + 2 * d * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m5 : polyL1 ap'.m5 ≤ polyL1 ap.m5 + 2 * d * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (by rw [polyL1_C_mul])))
      exact (polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul])
    have h_m6 : polyL1 ap'.m6 ≤ polyL1 ap.m6 + 2 * d * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      refine Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (Nat.add_le_add ?_ (by rw [polyL1_C_mul])))
      exact (polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul])
    have h_m7 : polyL1 ap'.m7 ≤ polyL1 ap.m7 + 2 * d * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m8 : polyL1 ap'.m8 ≤ polyL1 ap.m8 + 2 * d * (k6.natAbs * polyL1 p2P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_s6 : ap'.sc6.natAbs ≤ ap.sc6.natAbs + d * (k3.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    have h_s7 : ap'.sc7.natAbs ≤ ap.sc7.natAbs + 2 * d * (k3.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s8 : ap'.sc8.natAbs ≤ ap.sc8.natAbs + d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s9 : ap'.sc9.natAbs ≤ ap.sc9.natAbs + 2 * d * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul]))
    have h_s10 : ap'.sc10.natAbs ≤ ap.sc10.natAbs + d * (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s11 : ap'.sc11.natAbs ≤ ap.sc11.natAbs + 2 * d * (k5.natAbs * k6.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s12 : ap'.sc12.natAbs ≤ ap.sc12.natAbs + d * (k6.natAbs * k6.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    set L : ℕ := polyL1 p0P + polyL1 p1P + polyL1 p2P + 81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs)
    have hL2 : L * L ≤ 6561 * (sTot * sTot) := by
      have := Nat.mul_le_mul hL_le hL_le; linarith
    have hsq : d * (L * L) ≤ 6561 * (d * (sTot * sTot)) := by
      have := Nat.mul_le_mul_left d hL2; linarith
    have hL_id : L * L =
        polyL1 p0P * polyL1 p0P + 2 * (polyL1 p0P * polyL1 p1P) +
        (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) +
        2 * (polyL1 p1P * polyL1 p2P) + polyL1 p2P * polyL1 p2P +
        81 * (2 * (k3.natAbs * polyL1 p0P) + 2 * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) +
          2 * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) +
          2 * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) +
          2 * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) + 2 * (k6.natAbs * polyL1 p2P)) +
        6561 * (k3.natAbs * k3.natAbs + 2 * (k3.natAbs * k4.natAbs) +
          (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) +
          (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) +
          2 * (k5.natAbs * k6.natAbs) + k6.natAbs * k6.natAbs) := by
      dsimp only [L]; ring
    have hL_d : d * (L * L) =
        d * (polyL1 p0P * polyL1 p0P) + 2 * d * (polyL1 p0P * polyL1 p1P) +
        d * (2 * (polyL1 p0P * polyL1 p2P) + polyL1 p1P * polyL1 p1P) +
        2 * d * (polyL1 p1P * polyL1 p2P) + d * (polyL1 p2P * polyL1 p2P) +
        81 * (2 * d * (k3.natAbs * polyL1 p0P) + 2 * d * (k4.natAbs * polyL1 p0P + k3.natAbs * polyL1 p1P) +
          2 * d * (k5.natAbs * polyL1 p0P + k4.natAbs * polyL1 p1P + k3.natAbs * polyL1 p2P) +
          2 * d * (k6.natAbs * polyL1 p0P + k5.natAbs * polyL1 p1P + k4.natAbs * polyL1 p2P) +
          2 * d * (k6.natAbs * polyL1 p1P + k5.natAbs * polyL1 p2P) + 2 * d * (k6.natAbs * polyL1 p2P)) +
        6561 * (d * (k3.natAbs * k3.natAbs) + 2 * d * (k3.natAbs * k4.natAbs) +
          d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * d * (k3.natAbs * k6.natAbs + k4.natAbs * k5.natAbs) +
          d * (2 * (k4.natAbs * k6.natAbs) + k5.natAbs * k5.natAbs) +
          2 * d * (k5.natAbs * k6.natAbs) + d * (k6.natAbs * k6.natAbs)) := by
      rw [hL_id]; ring
    simp only [mkAccQ0Step, nat_add_eq, nat_mul_eq]
    clear hL_le hL2 hL_id hda hd2a
    omega
  · intro u v' w s
    have hprev := hnn u v' w s
    have hdiff : ap'.toVec13P.evalR u v' w s - ap.toVec13P.evalR u v' w s =
        (d : ℝ) * (reval u v' w p0P + reval u v' w p1P * s + reval u v' w p2P * s ^ 2 +
          (u + v' + w) ^ 4 * ((k3 : ℝ) * s ^ 3 + (k4 : ℝ) * s ^ 4 +
            (k5 : ℝ) * s ^ 5 + (k6 : ℝ) * s ^ 6)) ^ 2 := by
      simp only [AccQ0P.toVec13P, Vec13P.evalR, ap', reval_add, reval_mul, reval_pow,
        reval_C, reval_SAB3]
      push_cast; ring
    have hsqnn : 0 ≤ (d : ℝ) * (reval u v' w p0P + reval u v' w p1P * s +
        reval u v' w p2P * s ^ 2 + (u + v' + w) ^ 4 * ((k3 : ℝ) * s ^ 3 + (k4 : ℝ) * s ^ 4 +
          (k5 : ℝ) * s ^ 5 + (k6 : ℝ) * s ^ 6)) ^ 2 := by positivity
    linarith

/-- **Block `Q₀` soundness**: `evalQ0List` represents a homogeneous degree-8 `Vec13P` that is
pointwise `≥ 0` everywhere on `ℝ⁴` with `L¹` bounded by the returned majorant. -/
theorem evalQ0List_sound (B W mask half : ℕ) (sqs : List Q0Sq) :
    ∃ v : Vec13P, v.homog8 ∧
      v.toVec13 B = (evalQ0List (mkCtx2D B) W mask half sqs).1 ∧
      v.l1 ≤ (evalQ0List (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w s : ℝ, 0 ≤ v.evalR u v' w s := by
  have hstep : ∀ (sq : Q0Sq) (acc : AccQ0) (ap : AccQ0P),
      AccQ0Inv B acc ap → ∃ ap' : AccQ0P, AccQ0Inv B (stepQ0 (mkCtx2D B) W mask half acc sq) ap' := by
    intro sq acc ap h
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c7, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c8, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c9, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c10, x10, h10⟩ : ∃ c x, nextLane x9 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c11, x11, h11⟩ : ∃ c x, nextLane x10 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c12, x12, h12⟩ : ∃ c x, nextLane x11 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c13, x13, h13⟩ : ∃ c x, nextLane x12 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c14, x14, h14⟩ : ∃ c x, nextLane x13 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c15, x15, h15⟩ : ∃ c x, nextLane x14 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c16, x16, h16⟩ : ∃ c x, nextLane x15 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k3, x17, h17⟩ : ∃ c x, nextLane x16 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k4, x18, h18⟩ : ∃ c x, nextLane x17 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k5, x19, h19⟩ : ∃ c x, nextLane x18 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k6, x20, h20⟩ : ∃ c x, nextLane x19 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c21, x21, h21⟩ : ∃ c x, nextLane x20 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c22, x22, h22⟩ : ∃ c x, nextLane x21 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c23, x23, h23⟩ : ∃ c x, nextLane x22 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c24, x24, h24⟩ : ∃ c x, nextLane x23 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B3 := Nat.add B2 B0; let B4 := Nat.add B2 B2
    let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9; let B9_4 := Nat.add B9_2 B9_2
    let sA := Nat.add
      (Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
        (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5)) (Nat.add (Int.natAbs c6) (Int.natAbs c7))))
      (Nat.add
        (Nat.add (Nat.add (Int.natAbs c8) (Int.natAbs c9)) (Nat.add (Int.natAbs c10) (Int.natAbs c11)))
        (Nat.add (Nat.add (Int.natAbs c12) (Int.natAbs c13)) (Int.natAbs c14)))
    let sB := Nat.add
      (Nat.add (Nat.add (Int.natAbs c15) (Int.natAbs c16)) (Nat.add (Int.natAbs k3) (Int.natAbs k4)))
      (Nat.add (Nat.add (Int.natAbs k5) (Int.natAbs k6))
        (Nat.add (Nat.add (Int.natAbs c21) (Int.natAbs c22)) (Nat.add (Int.natAbs c23) (Int.natAbs c24))))
    let sTot := Nat.add sA sB
    let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B0)
    let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B2)
    let d3 := Int.add
      (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B0 B9_2)))
      (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
    let d4 := Int.add
      (Int.add (intShiftL c10 B9_4) (intShiftL c11 (Nat.add B0 B9_3)))
      (Int.add (Int.add (intShiftL c12 (Nat.add B2 B9_2)) (intShiftL c13 (Nat.add B3 B9))) (intShiftL c14 B4))
    let p0H := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3)) d4
    let p1H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c15) (intShiftL c21 B0)) (intShiftL c22 B9))
    let p2H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c16) (intShiftL c23 B0)) (intShiftL c24 B9))
    have heq : stepQ0 ctx W mask half acc sq =
        mkAccQ0Step acc sq.d sTot p0H p1H p2H k3 k4 k5 k6 := by
      unfold stepQ0
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19, h20, h21, h22, h23, h24]
      rfl
    rw [heq]
    set d1P : P3 := C c1 * W3 + C c2 * V3
    set d2P : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    set d3P : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    set d4P : P3 := C c10 * W3 ^ 4 + C c11 * (V3 * W3 ^ 3) + C c12 * (V3 ^ 2 * W3 ^ 2) +
      C c13 * (V3 ^ 3 * W3) + C c14 * V3 ^ 4
    set p0P : P3 := (((C c0 * SAB3 + d1P) * SAB3 + d2P) * SAB3 + d3P) * SAB3 + d4P
    set p1P : P3 := (C c15 * SAB3 + C c21 * V3 + C c22 * W3) * SAB3 ^ 3
    set p2P : P3 := (C c16 * SAB3 + C c23 * V3 + C c24 * W3) * SAB3 ^ 3
    obtain ⟨hp0H, hp0L1⟩ := polyL1_q0_p0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    have hp1H : p1P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hp2H : p2P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hp1L1 := polyL1_lin_deg1_mul_sab3 c15 c21 c22
    have hp2L1 := polyL1_lin_deg1_mul_sab3 c16 c23 c24
    have hkp0 : keval B p0P = p0H := by
      simp only [p0P, d1P, d2P, d3P, d4P, p0H, d1, d2, d3, d4, B0, B9, B2, B3, B4, B9_2, B9_3, B9_4, ctx,
        keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3, keval_SAB3,
        mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hkp1 : keval B p1P = p1H := by
      simp only [p1P, p1H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hkp2 : keval B p2P = p2H := by
      simp only [p2P, p2H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hL_le : polyL1 p0P + polyL1 p1P + polyL1 p2P +
        81 * (k3.natAbs + k4.natAbs + k5.natAbs + k6.natAbs) ≤ 81 * sTot := by
      dsimp only [p0P, p1P, p2P, d1P, d2P, d3P, d4P, sTot, sA, sB]
      simp only [nat_add_eq]
      omega
    exact stepQ0_core B acc ap sq.d sTot p0H p1H p2H k3 k4 k5 k6 p0P p1P p2P h
      hp0H hp1H hp2H hkp0 hkp1 hkp2 hL_le
  have hfold : ∀ (l : List Q0Sq) (acc : AccQ0) (ap : AccQ0P),
      AccQ0Inv B acc ap → ∃ ap' : AccQ0P, AccQ0Inv B (l.foldl (stepQ0 (mkCtx2D B) W mask half) acc) ap' := by
    intro l
    induction l with
    | nil => intro acc ap h; exact ⟨ap, h⟩
    | cons sq rest ih =>
      intro acc ap h
      obtain ⟨ap', h'⟩ := hstep sq acc ap h
      exact ih _ ap' h'
  have hinit : AccQ0Inv B zeroAccQ0 ⟨0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0,0,0⟩ := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      by simp [polyL1_zero, zeroAccQ0], fun u v' w s => by
        simp [AccQ0P.toVec13P, Vec13P.evalR]⟩
  obtain ⟨ap, hf0,hf1,hf2,hf3,hf4,hm3,hm4,hm5,hm6,hm7,hm8,hs6,hs7,hs8,hs9,hs10,hs11,hs12,
    hgf0,hgf1,hgf2,hgf3,hgf4,hgm3,hgm4,hgm5,hgm6,hgm7,hgm8,hl1,hnn⟩ := hfold sqs zeroAccQ0 _ hinit
  refine ⟨ap.toVec13P, ?_, ?_, ?_, hnn⟩
  · have hS4 := isHomog_pow isHomog_SAB3 4
    have hS8 := isHomog_pow isHomog_SAB3 8
    exact ⟨hgf0, hgf1, hgf2, hgf3.add (hgm3.mul hS4), hgf4.add (hgm4.mul hS4), hgm5.mul hS4,
      (hgm6.mul hS4).add (isHomog_C_mul _ hS8), (hgm7.mul hS4).add (isHomog_C_mul _ hS8),
      (hgm8.mul hS4).add (isHomog_C_mul _ hS8), isHomog_C_mul _ hS8, isHomog_C_mul _ hS8,
      isHomog_C_mul _ hS8, isHomog_C_mul _ hS8⟩
  · simp only [evalQ0List, AccQ0P.toVec13P, Vec13P.toVec13, keval_add, keval_mul, keval_pow,
      keval_C, keval_SAB3, mulSAB4_eq, mulSAB8_eq, int_add_eq, hf0, hf1, hf2, hf3, hf4, hm3, hm4,
      hm5, hm6, hm7, hm8, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  · unfold Vec13P.l1 AccQ0P.toVec13P evalQ0List
    dsimp only
    have hS4 : polyL1 (SAB3 ^ 4) ≤ 81 := polyL1_SAB3_pow 4
    have hS8 : polyL1 (SAB3 ^ 8) ≤ 6561 := polyL1_SAB3_pow 8
    have lm : ∀ P : P3, polyL1 (P * SAB3 ^ 4) ≤ 81 * polyL1 P := fun P =>
      (polyL1_mul P _).trans (by have := Nat.mul_le_mul_left (polyL1 P) hS4; linarith)
    have ls : ∀ c : ℤ, polyL1 (C c * SAB3 ^ 8) ≤ 6561 * c.natAbs := fun c => by
      rw [polyL1_C_mul]; have := Nat.mul_le_mul_left c.natAbs hS8; linarith
    have e3 := (polyL1_add ap.f3 (ap.m3 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m3) _)
    have e4 := (polyL1_add ap.f4 (ap.m4 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m4) _)
    have e5 := lm ap.m5
    have e6 := (polyL1_add (ap.m6 * SAB3 ^ 4) (C ap.sc6 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m6) (ls ap.sc6))
    have e7 := (polyL1_add (ap.m7 * SAB3 ^ 4) (C ap.sc7 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m7) (ls ap.sc7))
    have e8 := (polyL1_add (ap.m8 * SAB3 ^ 4) (C ap.sc8 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m8) (ls ap.sc8))
    have e9 := ls ap.sc9; have e10 := ls ap.sc10; have e11 := ls ap.sc11; have e12 := ls ap.sc12
    simp only [nat_mul_eq]
    omega

/-! ## Block `Q_s` Soundness (Multiplier `1 - s^2`) -/

private lemma polyL1_qs_r0 (c0 c1 c2 c3 c4 c5 : ℤ) :
    let d1 : P3 := C c1 * V3 + C c2 * W3
    let d2 : P3 := C c3 * V3 ^ 2 + C c4 * (V3 * W3) + C c5 * W3 ^ 2
    let r0 : P3 := ((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 ^ 2
    r0.IsHomogeneous 4 ∧
    polyL1 r0 ≤ 81 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs + c5.natAbs) := by
  intro d1 d2 r0
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hV).add (isHomog_C_mul _ hW)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hV 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hW 2))
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 :=
    (((isHomog_C_mul _ hS).add hd1).mul hS).add hd2
  refine ⟨hh2.mul (isHomog_pow hS 2), ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * V3) (C c2 * W3)
    have h1 : polyL1 (C c1 * V3) = c1.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * W3) = c2.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * V3 ^ 2 + C c4 * (V3 * W3)) (C c5 * W3 ^ 2)
    have h2 := polyL1_add (C c3 * V3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * V3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 2 0
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * W3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 0 2
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (C c0 * SAB3 + d1)) polyL1_SAB3)
    omega
  have l3 : polyL1 r0 ≤ polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) * 9 :=
    (polyL1_mul _ _).trans (Nat.mul_le_mul_left _ (polyL1_SAB3_pow 2))
  omega

private structure AccQsP where
  u0   : P3
  u1   : P3
  u2   : P3
  m2   : P3
  m3   : P3
  m4   : P3
  m5   : P3
  m6   : P3
  sc4  : ℤ
  sc5  : ℤ
  sc6  : ℤ
  sc7  : ℤ
  sc8  : ℤ
  sc9  : ℤ
  sc10 : ℤ

private noncomputable def AccQsP.evalU (a : AccQsP) (u v' w s : ℝ) : ℝ :=
  let s4 := (u + v' + w) ^ 4
  let s8 := (u + v' + w) ^ 8
  reval u v' w a.u0 + reval u v' w a.u1 * s +
  (reval u v' w a.u2 + reval u v' w a.m2 * s4) * s ^ 2 +
  (reval u v' w a.m3 * s4) * s ^ 3 +
  (reval u v' w a.m4 * s4 + (a.sc4 : ℝ) * s8) * s ^ 4 +
  (reval u v' w a.m5 * s4 + (a.sc5 : ℝ) * s8) * s ^ 5 +
  (reval u v' w a.m6 * s4 + (a.sc6 : ℝ) * s8) * s ^ 6 +
  ((a.sc7 : ℝ) * s8) * s ^ 7 +
  ((a.sc8 : ℝ) * s8) * s ^ 8 +
  ((a.sc9 : ℝ) * s8) * s ^ 9 +
  ((a.sc10 : ℝ) * s8) * s ^ 10

private noncomputable def AccQsP.toVec13P (a : AccQsP) : Vec13P :=
  let U0  := a.u0
  let U1  := a.u1
  let U2  := a.u2 + a.m2 * SAB3 ^ 4
  let U3  := a.m3 * SAB3 ^ 4
  let U4  := a.m4 * SAB3 ^ 4 + C a.sc4 * SAB3 ^ 8
  let U5  := a.m5 * SAB3 ^ 4 + C a.sc5 * SAB3 ^ 8
  let U6  := a.m6 * SAB3 ^ 4 + C a.sc6 * SAB3 ^ 8
  let U7  := C a.sc7 * SAB3 ^ 8
  let U8  := C a.sc8 * SAB3 ^ 8
  let U9  := C a.sc9 * SAB3 ^ 8
  let U10 := C a.sc10 * SAB3 ^ 8
  ⟨U0, U1, U2 - U0, U3 - U1, U4 - U2, U5 - U3, U6 - U4, U7 - U5, U8 - U6, U9 - U7,
   U10 - U8, -U9, -U10⟩

private def AccQsInv (B : ℕ) (acc : AccQs) (ap : AccQsP) : Prop :=
  keval B ap.u0 = acc.u0 ∧ keval B ap.u1 = acc.u1 ∧ keval B ap.u2 = acc.u2 ∧
  keval B ap.m2 = acc.m2 ∧ keval B ap.m3 = acc.m3 ∧ keval B ap.m4 = acc.m4 ∧
  keval B ap.m5 = acc.m5 ∧ keval B ap.m6 = acc.m6 ∧
  ap.sc4 = acc.sc4 ∧ ap.sc5 = acc.sc5 ∧ ap.sc6 = acc.sc6 ∧ ap.sc7 = acc.sc7 ∧
  ap.sc8 = acc.sc8 ∧ ap.sc9 = acc.sc9 ∧ ap.sc10 = acc.sc10 ∧
  ap.u0.IsHomogeneous 8 ∧ ap.u1.IsHomogeneous 8 ∧ ap.u2.IsHomogeneous 8 ∧
  ap.m2.IsHomogeneous 4 ∧ ap.m3.IsHomogeneous 4 ∧ ap.m4.IsHomogeneous 4 ∧
  ap.m5.IsHomogeneous 4 ∧ ap.m6.IsHomogeneous 4 ∧
  (polyL1 ap.u0 + polyL1 ap.u1 + polyL1 ap.u2 +
    81 * (polyL1 ap.m2 + polyL1 ap.m3 + polyL1 ap.m4 + polyL1 ap.m5 + polyL1 ap.m6) +
    6561 * (ap.sc4.natAbs + ap.sc5.natAbs + ap.sc6.natAbs + ap.sc7.natAbs + ap.sc8.natAbs +
      ap.sc9.natAbs + ap.sc10.natAbs) ≤ 6561 * acc.maj) ∧
  (∀ u v' w s : ℝ, 0 ≤ ap.evalU u v' w s)

private def mkAccQsStep (acc : AccQs) (d sTot : ℕ) (r0H r1H k2 k3 k4 k5 : ℤ) : AccQs :=
  let dI := Int.ofNat d
  let d2I := Int.add dI dI
  let r00 := Int.mul r0H r0H
  let r01 := Int.mul r0H r1H
  let r11 := Int.mul r1H r1H
  ⟨Int.add acc.u0 (Int.mul dI r00),
   Int.add acc.u1 (Int.mul d2I r01),
   Int.add acc.u2 (Int.mul dI r11),
   Int.add acc.m2 (Int.mul d2I (Int.mul k2 r0H)),
   Int.add acc.m3 (Int.mul d2I (Int.add (Int.mul k3 r0H) (Int.mul k2 r1H))),
   Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 r0H) (Int.mul k3 r1H))),
   Int.add acc.m5 (Int.mul d2I (Int.add (Int.mul k5 r0H) (Int.mul k4 r1H))),
   Int.add acc.m6 (Int.mul d2I (Int.mul k5 r1H)),
   Int.add acc.sc4  (Int.mul dI (Int.mul k2 k2)),
   Int.add acc.sc5  (Int.mul d2I (Int.mul k2 k3)),
   Int.add acc.sc6  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k2 k4)) (Int.mul k3 k3))),
   Int.add acc.sc7  (Int.mul d2I (Int.add (Int.mul k2 k5) (Int.mul k3 k4))),
   Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4))),
   Int.add acc.sc9  (Int.mul d2I (Int.mul k4 k5)),
   Int.add acc.sc10 (Int.mul dI (Int.mul k5 k5)),
   Nat.add acc.maj (Nat.mul d (Nat.mul sTot sTot))⟩

private lemma stepQs_core (B : ℕ) (acc : AccQs) (ap : AccQsP) (d sTot : ℕ)
    (r0H r1H k2 k3 k4 k5 : ℤ) (r0P r1P : P3)
    (h : AccQsInv B acc ap)
    (hr0H : r0P.IsHomogeneous 4) (hr1H : r1P.IsHomogeneous 4)
    (hkr0 : keval B r0P = r0H) (hkr1 : keval B r1P = r1H)
    (hL_le : polyL1 r0P + polyL1 r1P +
      81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs) ≤ 81 * sTot) :
    ∃ ap' : AccQsP, AccQsInv B (mkAccQsStep acc d sTot r0H r1H k2 k3 k4 k5) ap' := by
  obtain ⟨hu0,hu1,hu2,hm2,hm3,hm4,hm5,hm6,hs4,hs5,hs6,hs7,hs8,hs9,hs10,
    hgu0,hgu1,hgu2,hgm2,hgm3,hgm4,hgm5,hgm6,hl1,hnn⟩ := h
  set ap' : AccQsP :=
    ⟨ap.u0 + C (d : ℤ) * (r0P * r0P),
     ap.u1 + C (2 * (d : ℤ)) * (r0P * r1P),
     ap.u2 + C (d : ℤ) * (r1P * r1P),
     ap.m2 + C (2 * (d : ℤ)) * (C k2 * r0P),
     ap.m3 + C (2 * (d : ℤ)) * (C k3 * r0P + C k2 * r1P),
     ap.m4 + C (2 * (d : ℤ)) * (C k4 * r0P + C k3 * r1P),
     ap.m5 + C (2 * (d : ℤ)) * (C k5 * r0P + C k4 * r1P),
     ap.m6 + C (2 * (d : ℤ)) * (C k5 * r1P),
     ap.sc4 + (d : ℤ) * (k2 * k2),
     ap.sc5 + (2 * (d : ℤ)) * (k2 * k3),
     ap.sc6 + (d : ℤ) * (2 * (k2 * k4) + k3 * k3),
     ap.sc7 + (2 * (d : ℤ)) * (k2 * k5 + k3 * k4),
     ap.sc8 + (d : ℤ) * (2 * (k3 * k5) + k4 * k4),
     ap.sc9 + (2 * (d : ℤ)) * (k4 * k5),
     ap.sc10 + (d : ℤ) * (k5 * k5)⟩
  refine ⟨ap', ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu0, hkr0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu1, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hu2, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm2, hkr0, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm3, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm4, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm5, hkr0, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', keval_add, keval_mul, keval_C, hm6, hkr1, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs4, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs5, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs6, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs7, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs8, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · simp only [mkAccQsStep, ap', hs9, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]; ring
  · simp only [mkAccQsStep, ap', hs10, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
  · exact hgu0.add (isHomog_C_mul _ (hr0H.mul hr0H))
  · exact hgu1.add (isHomog_C_mul _ (hr0H.mul hr1H))
  · exact hgu2.add (isHomog_C_mul _ (hr1H.mul hr1H))
  · exact hgm2.add (isHomog_C_mul _ (isHomog_C_mul _ hr0H))
  · exact hgm3.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm4.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm5.add (isHomog_C_mul _ ((isHomog_C_mul _ hr0H).add (isHomog_C_mul _ hr1H)))
  · exact hgm6.add (isHomog_C_mul _ (isHomog_C_mul _ hr1H))
  · have hda : (d : ℤ).natAbs = d := Int.natAbs_natCast d
    have hd2a : (2 * (d : ℤ)).natAbs = 2 * d := by exact_mod_cast Int.natAbs_natCast (2 * d)
    have h_u0 : polyL1 ap'.u0 ≤ polyL1 ap.u0 + d * (polyL1 r0P * polyL1 r0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_u1 : polyL1 ap'.u1 ≤ polyL1 ap.u1 + 2 * d * (polyL1 r0P * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_u2 : polyL1 ap'.u2 ≤ polyL1 ap.u2 + d * (polyL1 r1P * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
    have h_m2 : polyL1 ap'.m2 ≤ polyL1 ap.m2 + 2 * d * (k2.natAbs * polyL1 r0P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_m3 : polyL1 ap'.m3 ≤ polyL1 ap.m3 + 2 * d * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m4 : polyL1 ap'.m4 ≤ polyL1 ap.m4 + 2 * d * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m5 : polyL1 ap'.m5 ≤ polyL1 ap.m5 + 2 * d * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((polyL1_add _ _).trans (by rw [polyL1_C_mul, polyL1_C_mul]))
    have h_m6 : polyL1 ap'.m6 ≤ polyL1 ap.m6 + 2 * d * (k5.natAbs * polyL1 r1P) := by
      refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
      rw [polyL1_C_mul, hd2a, polyL1_C_mul]
    have h_s4 : ap'.sc4.natAbs ≤ ap.sc4.natAbs + d * (k2.natAbs * k2.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    have h_s5 : ap'.sc5.natAbs ≤ ap.sc5.natAbs + 2 * d * (k2.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s6 : ap'.sc6.natAbs ≤ ap.sc6.natAbs + d * (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s7 : ap'.sc7.natAbs ≤ ap.sc7.natAbs + 2 * d * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a]
      exact Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul]))
    have h_s8 : ap'.sc8.natAbs ≤ ap.sc8.natAbs + d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda]
      refine Nat.mul_le_mul_left _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (by rw [Int.natAbs_mul])))
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h_s9 : ap'.sc9.natAbs ≤ ap.sc9.natAbs + 2 * d * (k4.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hd2a, Int.natAbs_mul]
    have h_s10 : ap'.sc10.natAbs ≤ ap.sc10.natAbs + d * (k5.natAbs * k5.natAbs) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, hda, Int.natAbs_mul]
    set L : ℕ := polyL1 r0P + polyL1 r1P + 81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs)
    have hL2 : L * L ≤ 6561 * (sTot * sTot) := by
      have := Nat.mul_le_mul hL_le hL_le; linarith
    have hsq : d * (L * L) ≤ 6561 * (d * (sTot * sTot)) := by
      have := Nat.mul_le_mul_left d hL2; linarith
    have hL_id : L * L =
        polyL1 r0P * polyL1 r0P + 2 * (polyL1 r0P * polyL1 r1P) + polyL1 r1P * polyL1 r1P +
        81 * (2 * (k2.natAbs * polyL1 r0P) + 2 * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) +
          2 * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) +
          2 * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) + 2 * (k5.natAbs * polyL1 r1P)) +
        6561 * (k2.natAbs * k2.natAbs + 2 * (k2.natAbs * k3.natAbs) +
          (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) +
          2 * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) +
          (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * (k4.natAbs * k5.natAbs) + k5.natAbs * k5.natAbs) := by
      dsimp only [L]; ring
    have hL_d : d * (L * L) =
        d * (polyL1 r0P * polyL1 r0P) + 2 * d * (polyL1 r0P * polyL1 r1P) + d * (polyL1 r1P * polyL1 r1P) +
        81 * (2 * d * (k2.natAbs * polyL1 r0P) + 2 * d * (k3.natAbs * polyL1 r0P + k2.natAbs * polyL1 r1P) +
          2 * d * (k4.natAbs * polyL1 r0P + k3.natAbs * polyL1 r1P) +
          2 * d * (k5.natAbs * polyL1 r0P + k4.natAbs * polyL1 r1P) + 2 * d * (k5.natAbs * polyL1 r1P)) +
        6561 * (d * (k2.natAbs * k2.natAbs) + 2 * d * (k2.natAbs * k3.natAbs) +
          d * (2 * (k2.natAbs * k4.natAbs) + k3.natAbs * k3.natAbs) +
          2 * d * (k2.natAbs * k5.natAbs + k3.natAbs * k4.natAbs) +
          d * (2 * (k3.natAbs * k5.natAbs) + k4.natAbs * k4.natAbs) +
          2 * d * (k4.natAbs * k5.natAbs) + d * (k5.natAbs * k5.natAbs)) := by
      rw [hL_id]; ring
    simp only [mkAccQsStep, nat_add_eq, nat_mul_eq]
    clear hL_le hL2 hL_id hda hd2a
    omega
  · intro u v' w s
    have hprev := hnn u v' w s
    have hdiff : ap'.evalU u v' w s - ap.evalU u v' w s =
        (d : ℝ) * (reval u v' w r0P + reval u v' w r1P * s +
          (u + v' + w) ^ 4 * ((k2 : ℝ) * s ^ 2 + (k3 : ℝ) * s ^ 3 +
            (k4 : ℝ) * s ^ 4 + (k5 : ℝ) * s ^ 5)) ^ 2 := by
      simp only [AccQsP.evalU, ap', reval_add, reval_mul, reval_C]
      push_cast; ring
    have hsqnn : 0 ≤ (d : ℝ) * (reval u v' w r0P + reval u v' w r1P * s +
        (u + v' + w) ^ 4 * ((k2 : ℝ) * s ^ 2 + (k3 : ℝ) * s ^ 3 +
          (k4 : ℝ) * s ^ 4 + (k5 : ℝ) * s ^ 5)) ^ 2 := by positivity
    linarith

/-- **Block `Q_s` soundness**: `evalQsList` represents a homogeneous degree-8 `Vec13P` that is
`≥ 0` for all `s ∈ [-1, 1]` with `L¹` bounded by the returned majorant. -/
theorem evalQsList_sound (B W mask half : ℕ) (sqs : List QsSq) :
    ∃ v : Vec13P, v.homog8 ∧
      v.toVec13 B = (evalQsList (mkCtx2D B) W mask half sqs).1 ∧
      v.l1 ≤ (evalQsList (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w s : ℝ, -1 ≤ s → s ≤ 1 → 0 ≤ v.evalR u v' w s := by
  have hstep : ∀ (sq : QsSq) (acc : AccQs) (ap : AccQsP),
      AccQsInv B acc ap → ∃ ap' : AccQsP, AccQsInv B (stepQs (mkCtx2D B) W mask half acc sq) ap' := by
    intro sq acc ap h
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k2, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k3, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k4, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨k5, x10, h10⟩ : ∃ c x, nextLane x9 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c11, x11, h11⟩ : ∃ c x, nextLane x10 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c12, x12, h12⟩ : ∃ c x, nextLane x11 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B9_2 := Nat.add B9 B9
    let sA := Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Int.natAbs c4) (Int.natAbs c5))
    let sB := Nat.add (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs k2)) (Nat.add (Int.natAbs k3) (Int.natAbs k4)))
      (Nat.add (Nat.add (Int.natAbs k5) (Int.natAbs c11)) (Int.natAbs c12))
    let sTot := Nat.add sA sB
    let d1 := Int.add (intShiftL c1 B0) (intShiftL c2 B9)
    let d2 := Int.add (Int.add (intShiftL c3 B2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B9_2)
    let r0H := mulSAB2 ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)
    let r1H := mulSAB3 ctx (Int.add (Int.add (mulSAB ctx c6) (intShiftL c11 B0)) (intShiftL c12 B9))
    have heq : stepQs ctx W mask half acc sq =
        mkAccQsStep acc sq.d sTot r0H r1H k2 k3 k4 k5 := by
      unfold stepQs
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
      rfl
    rw [heq]
    set r0P : P3 := ((C c0 * SAB3 + (C c1 * V3 + C c2 * W3)) * SAB3 +
      (C c3 * V3 ^ 2 + C c4 * (V3 * W3) + C c5 * W3 ^ 2)) * SAB3 ^ 2
    set r1P : P3 := (C c6 * SAB3 + C c11 * V3 + C c12 * W3) * SAB3 ^ 3
    obtain ⟨hr0H, hr0L1⟩ := polyL1_qs_r0 c0 c1 c2 c3 c4 c5
    have hr1H : r1P.IsHomogeneous 4 :=
      (((isHomog_C_mul _ isHomog_SAB3).add (isHomog_C_mul _ isHomog_V3)).add
        (isHomog_C_mul _ isHomog_W3)).mul (isHomog_pow isHomog_SAB3 3)
    have hr1L1 := polyL1_lin_deg1_mul_sab3 c6 c11 c12
    have hkr0 : keval B r0P = r0H := by
      simp only [r0P, r0H, d1, d2, B0, B9, B2, B9_2, ctx, keval_add, keval_mul, keval_pow, keval_C,
        keval_V3, keval_W3, keval_SAB3, mulSAB2_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq,
        mkCtx2D_B9_eq, int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hkr1 : keval B r1P = r1H := by
      simp only [r1P, r1H, B0, B9, ctx, keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3,
        keval_SAB3, mulSAB3_eq, mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, two_pow_nine_mul]
    have hL_le : polyL1 r0P + polyL1 r1P +
        81 * (k2.natAbs + k3.natAbs + k4.natAbs + k5.natAbs) ≤ 81 * sTot := by
      dsimp only [r0P, r1P, sTot, sA, sB]
      simp only [nat_add_eq]
      omega
    exact stepQs_core B acc ap sq.d sTot r0H r1H k2 k3 k4 k5 r0P r1P h hr0H hr1H hkr0 hkr1 hL_le
  have hfold : ∀ (l : List QsSq) (acc : AccQs) (ap : AccQsP),
      AccQsInv B acc ap → ∃ ap' : AccQsP, AccQsInv B (l.foldl (stepQs (mkCtx2D B) W mask half) acc) ap' := by
    intro l
    induction l with
    | nil => intro acc ap h; exact ⟨ap, h⟩
    | cons sq rest ih =>
      intro acc ap h
      obtain ⟨ap', h'⟩ := hstep sq acc ap h
      exact ih _ ap' h'
  have hinit : AccQsInv B zeroAccQs ⟨0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0⟩ := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _,
      by simp [polyL1_zero, zeroAccQs], fun u v' w s => by simp [AccQsP.evalU]⟩
  obtain ⟨ap, hu0,hu1,hu2,hm2,hm3,hm4,hm5,hm6,hs4,hs5,hs6,hs7,hs8,hs9,hs10,
    hgu0,hgu1,hgu2,hgm2,hgm3,hgm4,hgm5,hgm6,hl1,hnn⟩ := hfold sqs zeroAccQs _ hinit
  refine ⟨ap.toVec13P, ?_, ?_, ?_, ?_⟩
  · have hS4 := isHomog_pow isHomog_SAB3 4
    have hS8 := isHomog_pow isHomog_SAB3 8
    have hU2 := hgu2.add (hgm2.mul hS4)
    have hU3 := hgm3.mul hS4
    have hU4 := (hgm4.mul hS4).add (isHomog_C_mul ap.sc4 hS8)
    have hU5 := (hgm5.mul hS4).add (isHomog_C_mul ap.sc5 hS8)
    have hU6 := (hgm6.mul hS4).add (isHomog_C_mul ap.sc6 hS8)
    have hU7 := isHomog_C_mul ap.sc7 hS8
    have hU8 := isHomog_C_mul ap.sc8 hS8
    have hU9 := isHomog_C_mul ap.sc9 hS8
    have hU10 := isHomog_C_mul ap.sc10 hS8
    exact ⟨hgu0, hgu1, isHomog_sub hU2 hgu0, isHomog_sub hU3 hgu1, isHomog_sub hU4 hU2,
      isHomog_sub hU5 hU3, isHomog_sub hU6 hU4, isHomog_sub hU7 hU5, isHomog_sub hU8 hU6,
      isHomog_sub hU9 hU7, isHomog_sub hU10 hU8, hU9.neg, hU10.neg⟩
  · simp only [evalQsList, AccQsP.toVec13P, Vec13P.toVec13, keval_add, keval_sub, keval_neg,
      keval_mul, keval_pow, keval_C, keval_SAB3, mulSAB4_eq, mulSAB8_eq, int_add_eq, int_sub_eq,
      int_neg_eq, hu0, hu1, hu2, hm2, hm3, hm4, hm5, hm6, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
  · unfold Vec13P.l1 AccQsP.toVec13P evalQsList
    dsimp only
    have hS4 : polyL1 (SAB3 ^ 4) ≤ 81 := polyL1_SAB3_pow 4
    have hS8 : polyL1 (SAB3 ^ 8) ≤ 6561 := polyL1_SAB3_pow 8
    have lm : ∀ P : P3, polyL1 (P * SAB3 ^ 4) ≤ 81 * polyL1 P := fun P =>
      (polyL1_mul P _).trans (by have := Nat.mul_le_mul_left (polyL1 P) hS4; linarith)
    have ls : ∀ c : ℤ, polyL1 (C c * SAB3 ^ 8) ≤ 6561 * c.natAbs := fun c => by
      rw [polyL1_C_mul]; have := Nat.mul_le_mul_left c.natAbs hS8; linarith
    set U0 := ap.u0; set U1 := ap.u1; set U2 := ap.u2 + ap.m2 * SAB3 ^ 4
    set U3 := ap.m3 * SAB3 ^ 4
    set U4 := ap.m4 * SAB3 ^ 4 + C ap.sc4 * SAB3 ^ 8
    set U5 := ap.m5 * SAB3 ^ 4 + C ap.sc5 * SAB3 ^ 8
    set U6 := ap.m6 * SAB3 ^ 4 + C ap.sc6 * SAB3 ^ 8
    set U7 := C ap.sc7 * SAB3 ^ 8; set U8 := C ap.sc8 * SAB3 ^ 8
    set U9 := C ap.sc9 * SAB3 ^ 8; set U10 := C ap.sc10 * SAB3 ^ 8
    have e2 := polyL1_sub U2 U0; have e3 := polyL1_sub U3 U1; have e4 := polyL1_sub U4 U2
    have e5 := polyL1_sub U5 U3; have e6 := polyL1_sub U6 U4; have e7 := polyL1_sub U7 U5
    have e8 := polyL1_sub U8 U6; have e9 := polyL1_sub U9 U7; have e10 := polyL1_sub U10 U8
    have e11 := polyL1_neg U9; have e12 := polyL1_neg U10
    have u2b := (polyL1_add ap.u2 (ap.m2 * SAB3 ^ 4)).trans (Nat.add_le_add_left (lm ap.m2) _)
    have u3b := lm ap.m3
    have u4b := (polyL1_add (ap.m4 * SAB3 ^ 4) (C ap.sc4 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m4) (ls ap.sc4))
    have u5b := (polyL1_add (ap.m5 * SAB3 ^ 4) (C ap.sc5 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m5) (ls ap.sc5))
    have u6b := (polyL1_add (ap.m6 * SAB3 ^ 4) (C ap.sc6 * SAB3 ^ 8)).trans (Nat.add_le_add (lm ap.m6) (ls ap.sc6))
    have u7b := ls ap.sc7; have u8b := ls ap.sc8; have u9b := ls ap.sc9; have u10b := ls ap.sc10
    dsimp only [U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10] at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hl1 ⊢
    simp only [nat_mul_eq]
    omega
  · intro u v' w s hs1 hs2
    have h1ms2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hmul : ap.toVec13P.evalR u v' w s = (1 - s ^ 2) * ap.evalU u v' w s := by
      simp only [AccQsP.toVec13P, AccQsP.evalU, Vec13P.evalR, reval_add, reval_sub, reval_neg,
        reval_mul, reval_pow, reval_C, reval_SAB3]
      ring
    rw [hmul]
    exact mul_nonneg h1ms2 (hnn u v' w s)

/-! ## Pure-2D Blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}` Soundness -/

private lemma polyL1_q2d_p (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ) :
    let d1 : P3 := C c1 * W3 + C c2 * V3
    let d2 : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    let d3 : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    let pH : P3 := ((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3 + d3
    pH.IsHomogeneous 3 ∧
    polyL1 pH ≤ 27 * (c0.natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs +
      c5.natAbs + c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs) := by
  intro d1 d2 d3 pH
  have hV := isHomog_V3; have hW := isHomog_W3; have hS := isHomog_SAB3
  have hd1 : d1.IsHomogeneous 1 := (isHomog_C_mul _ hW).add (isHomog_C_mul _ hV)
  have hd2 : d2.IsHomogeneous 2 :=
    ((isHomog_C_mul _ (isHomog_pow hW 2)).add (isHomog_C_mul _ (hV.mul hW))).add
      (isHomog_C_mul _ (isHomog_pow hV 2))
  have hd3 : d3.IsHomogeneous 3 :=
    (((isHomog_C_mul _ (isHomog_pow hW 3)).add (isHomog_C_mul _ (hV.mul (isHomog_pow hW 2)))).add
      (isHomog_C_mul _ ((isHomog_pow hV 2).mul hW))).add (isHomog_C_mul _ (isHomog_pow hV 3))
  have hh2 : ((C c0 * SAB3 + d1) * SAB3 + d2).IsHomogeneous 2 :=
    (((isHomog_C_mul _ hS).add hd1).mul hS).add hd2
  refine ⟨(hh2.mul hS).add hd3, ?_⟩
  have l_d1 : polyL1 d1 ≤ c1.natAbs + c2.natAbs := by
    dsimp only [d1]
    have := polyL1_add (C c1 * W3) (C c2 * V3)
    have h1 : polyL1 (C c1 * W3) = c1.natAbs := by rw [polyL1_C_mul, W3, polyL1_X, mul_one]
    have h2 : polyL1 (C c2 * V3) = c2.natAbs := by rw [polyL1_C_mul, V3, polyL1_X, mul_one]
    omega
  have l_d2 : polyL1 d2 ≤ c3.natAbs + c4.natAbs + c5.natAbs := by
    dsimp only [d2]
    have h1 := polyL1_add (C c3 * W3 ^ 2 + C c4 * (V3 * W3)) (C c5 * V3 ^ 2)
    have h2 := polyL1_add (C c3 * W3 ^ 2) (C c4 * (V3 * W3))
    have e3 : polyL1 (C c3 * W3 ^ 2) ≤ c3.natAbs := by simpa using polyL1_C_mul_VW c3 0 2
    have e4 : polyL1 (C c4 * (V3 * W3)) ≤ c4.natAbs := by simpa using polyL1_C_mul_VW c4 1 1
    have e5 : polyL1 (C c5 * V3 ^ 2) ≤ c5.natAbs := by simpa using polyL1_C_mul_VW c5 2 0
    omega
  have l_d3 : polyL1 d3 ≤ c6.natAbs + c7.natAbs + c8.natAbs + c9.natAbs := by
    dsimp only [d3]
    have h1 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3)) (C c9 * V3 ^ 3)
    have h2 := polyL1_add (C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2)) (C c8 * (V3 ^ 2 * W3))
    have h3 := polyL1_add (C c6 * W3 ^ 3) (C c7 * (V3 * W3 ^ 2))
    have e6 : polyL1 (C c6 * W3 ^ 3) ≤ c6.natAbs := by simpa using polyL1_C_mul_VW c6 0 3
    have e7 : polyL1 (C c7 * (V3 * W3 ^ 2)) ≤ c7.natAbs := by simpa using polyL1_C_mul_VW c7 1 2
    have e8 : polyL1 (C c8 * (V3 ^ 2 * W3)) ≤ c8.natAbs := by simpa using polyL1_C_mul_VW c8 2 1
    have e9 : polyL1 (C c9 * V3 ^ 3) ≤ c9.natAbs := by simpa using polyL1_C_mul_VW c9 3 0
    omega
  have l_c0 := polyL1_C_mul_SAB3 c0
  have l1 : polyL1 (C c0 * SAB3 + d1) ≤ 3 * c0.natAbs + polyL1 d1 :=
    (polyL1_add _ _).trans (Nat.add_le_add_right l_c0 _)
  have l2 : polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) ≤ 3 * polyL1 (C c0 * SAB3 + d1) + polyL1 d2 := by
    have := polyL1_add ((C c0 * SAB3 + d1) * SAB3) d2
    have := (polyL1_mul (C c0 * SAB3 + d1) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 (C c0 * SAB3 + d1)) polyL1_SAB3)
    omega
  have l3 : polyL1 pH ≤ 3 * polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2) + polyL1 d3 := by
    dsimp only [pH]
    have := polyL1_add (((C c0 * SAB3 + d1) * SAB3 + d2) * SAB3) d3
    have := (polyL1_mul ((C c0 * SAB3 + d1) * SAB3 + d2) SAB3).trans
      (Nat.mul_le_mul_left (polyL1 ((C c0 * SAB3 + d1) * SAB3 + d2)) polyL1_SAB3)
    omega
  omega

/-- **2D block soundness**: `evalQ2DList` represents a homogeneous degree-6 polynomial `P : P3`
that is pointwise `≥ 0` on `ℝ³` with `polyL1 P ≤ (evalQ2DList ...).2`. -/
theorem evalQ2DList_sound (B W mask half : ℕ) (sqs : List Q2DSq) :
    ∃ P : P3, P.IsHomogeneous 6 ∧
      keval B P = (evalQ2DList (mkCtx2D B) W mask half sqs).1 ∧
      polyL1 P ≤ (evalQ2DList (mkCtx2D B) W mask half sqs).2 ∧
      ∀ u v' w : ℝ, 0 ≤ reval u v' w P := by
  have hstep : ∀ (sq : Q2DSq) (acc : ℤ × ℕ) (P : P3),
      P.IsHomogeneous 6 → keval B P = acc.1 → polyL1 P ≤ 729 * acc.2 →
      (∀ u v' w : ℝ, 0 ≤ reval u v' w P) →
      ∃ P' : P3, P'.IsHomogeneous 6 ∧
        keval B P' = (stepQ2D (mkCtx2D B) W mask half acc sq).1 ∧
        polyL1 P' ≤ 729 * (stepQ2D (mkCtx2D B) W mask half acc sq).2 ∧
        ∀ u v' w : ℝ, 0 ≤ reval u v' w P' := by
    intro sq acc P hH hK hL hN
    obtain ⟨c0, x0, h0⟩ : ∃ c x, nextLane sq.packed mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c1, x1, h1⟩ : ∃ c x, nextLane x0 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c2, x2, h2⟩ : ∃ c x, nextLane x1 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c3, x3, h3⟩ : ∃ c x, nextLane x2 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c4, x4, h4⟩ : ∃ c x, nextLane x3 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c5, x5, h5⟩ : ∃ c x, nextLane x4 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c6, x6, h6⟩ : ∃ c x, nextLane x5 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c7, x7, h7⟩ : ∃ c x, nextLane x6 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c8, x8, h8⟩ : ∃ c x, nextLane x7 mask half W = (c, x) := ⟨_, _, rfl⟩
    obtain ⟨c9, x9, h9⟩ : ∃ c x, nextLane x8 mask half W = (c, x) := ⟨_, _, rfl⟩
    let ctx := mkCtx2D B
    let B0 := ctx.B; let B9 := ctx.B9
    let B2 := Nat.add B0 B0; let B3 := Nat.add B2 B0
    let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9
    let sTot := Nat.add
      (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5))
        (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9))))
    let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B0)
    let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B0 B9))) (intShiftL c5 B2)
    let d3 := Int.add
      (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B0 B9_2)))
      (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
    let pHVal := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3
    have heq : stepQ2D ctx W mask half acc sq =
        (Int.add acc.1 (Int.mul (Int.ofNat sq.d) (Int.mul pHVal pHVal)),
         Nat.add acc.2 (Nat.mul sq.d (Nat.mul sTot sTot))) := by
      unfold stepQ2D
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      rfl
    rw [heq]
    set d1P : P3 := C c1 * W3 + C c2 * V3
    set d2P : P3 := C c3 * W3 ^ 2 + C c4 * (V3 * W3) + C c5 * V3 ^ 2
    set d3P : P3 := C c6 * W3 ^ 3 + C c7 * (V3 * W3 ^ 2) + C c8 * (V3 ^ 2 * W3) + C c9 * V3 ^ 3
    set pH : P3 := ((C c0 * SAB3 + d1P) * SAB3 + d2P) * SAB3 + d3P
    set P' : P3 := P + C (sq.d : ℤ) * (pH * pH)
    obtain ⟨hpH, hpL1⟩ := polyL1_q2d_p c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    have hkp : keval B pH = pHVal := by
      simp only [pH, d1P, d2P, d3P, pHVal, d1, d2, d3, B0, B9, B2, B3, B9_2, B9_3, ctx,
        keval_add, keval_mul, keval_pow, keval_C, keval_V3, keval_W3, keval_SAB3,
        mulSAB_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq,
        int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    refine ⟨P', hH.add (isHomog_C_mul _ (hpH.mul hpH)), ?_, ?_, ?_⟩
    · simp only [P', keval_add, keval_mul, keval_C, hK, hkp, int_add_eq, int_mul_eq, Int.ofNat_eq_natCast]
    · have hda : (sq.d : ℤ).natAbs = sq.d := Int.natAbs_natCast sq.d
      have h1 : polyL1 P' ≤ polyL1 P + sq.d * (polyL1 pH * polyL1 pH) := by
        refine (polyL1_add _ _).trans (Nat.add_le_add_left ?_ _)
        rw [polyL1_C_mul, hda]; exact Nat.mul_le_mul_left _ (polyL1_mul _ _)
      have hpL1' : polyL1 pH ≤ 27 * sTot := by
        dsimp only [pH, d1P, d2P, d3P, sTot]; simp only [nat_add_eq]; omega
      have h2 : polyL1 pH * polyL1 pH ≤ 729 * (sTot * sTot) := by
        have := Nat.mul_le_mul hpL1' hpL1'; linarith
      have h3 : sq.d * (polyL1 pH * polyL1 pH) ≤ 729 * (sq.d * (sTot * sTot)) := by
        have := Nat.mul_le_mul_left sq.d h2; linarith
      simp only [nat_add_eq, nat_mul_eq]
      linarith
    · intro u v' w
      simp only [P', reval_add, reval_mul, reval_C]
      push_cast
      have := hN u v' w
      have hsq : 0 ≤ (sq.d : ℝ) * (reval u v' w pH * reval u v' w pH) := by
        have : reval u v' w pH * reval u v' w pH = (reval u v' w pH) ^ 2 := by ring
        rw [this]; positivity
      linarith
  have hfold : ∀ (l : List Q2DSq) (acc : ℤ × ℕ) (P : P3),
      P.IsHomogeneous 6 → keval B P = acc.1 → polyL1 P ≤ 729 * acc.2 →
      (∀ u v' w : ℝ, 0 ≤ reval u v' w P) →
      ∃ P' : P3, P'.IsHomogeneous 6 ∧
        keval B P' = (l.foldl (stepQ2D (mkCtx2D B) W mask half) acc).1 ∧
        polyL1 P' ≤ 729 * (l.foldl (stepQ2D (mkCtx2D B) W mask half) acc).2 ∧
        ∀ u v' w : ℝ, 0 ≤ reval u v' w P' := by
    intro l
    induction l with
    | nil => intro acc P hH hK hL hN; exact ⟨P, hH, hK, hL, hN⟩
    | cons sq rest ih =>
      intro acc P hH hK hL hN
      obtain ⟨P', hH', hK', hL', hN'⟩ := hstep sq acc P hH hK hL hN
      exact ih _ P' hH' hK' hL' hN'
  obtain ⟨P, hH, hK, hL, hN⟩ := hfold sqs (0, 0) 0 (isHomogeneous_zero _ _ _) rfl
    (by simp [polyL1_zero]) (fun _ _ _ => by simp)
  exact ⟨P, hH, hK, hL, hN⟩

end YuQ9.Cert.Poly3D


