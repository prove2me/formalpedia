-- Prove2me | Definitions.hex_96.hex_24.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S2
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_S2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:47:47.306543+00:00
-- url     : https://prove2.me/theorems/9624a55f-9b68-4ff4-9d02-fe7eb7108094
-- title:
--   ENUM library S2: the collection pass, part 2 (bucket header)
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Specification and cost of the header step of the collection pass: for virtual bucket $u$ it decodes the element $k_2=\lfloor u/2\rfloor$ of the second half list, computes its residue and selects the bucket $(P-u_2)\bmod P$ or $(2P-1-u_2)\bmod P$ according to the parity of $u$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_f6.hex_48.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_G
import Definitions.hex_c0.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S
set_option maxHeartbeats 1000000
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section COL
variable {K Wb : ℕ} {low : ℕ → ℤ}
set_option maxHeartbeats 8000000 in
theorem Sem_hdr (n t2 l2 c2 d2 TC2 SF ZT V Zmax CF p q gw gm P P2m1 tw c m : ℕ) (Zf : ℕ → ℤ)
    (tc bc Xv Av Bv : ℕ) (sα c0 : ℤ) (Cf : ℕ → ℕ) (x : St)
    (hdis : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn1 : t2 + l2 ≤ n) (hn2 : c2 + d2 ≤ n)
    (hSF : 2 ≤ SF) (hSFK : SF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hTC : 2 ≤ TC2) (hTCK : TC2 < K)
    (hCF : 2 ≤ CF) (hCFK : CF < K) (dSZ : SF ≠ ZT) (dSC : SF ≠ CF)
    (hZf : ∀ j, x ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (htc : x TC2 ((c / 2) / 2 ^ d2) = tc) (htc3 : tc < 3 ^ l2) (hbc : (c / 2) % 2 ^ d2 = bc)
    (hC : ∀ b, x CF b = Cf b)
    (hX : (hkey Zf t2 l2 c2 d2 tc bc * sα + c0) % (p : ℤ) = Xv)
    (hA : ((gw : ℤ) - (tnz l2 tc : ℤ) * gm) * P + ((P : ℤ) - (Xv : ℤ) / q) % P = Av)
    (hB : ((gw : ℤ) - (tnz l2 tc : ℤ) * gm) * P + ((P2m1 : ℤ) - (Xv : ℤ) / q) % P = Bv)
    (htw : tw ≤ 1)
    (hKV : |hkey Zf t2 l2 c2 d2 tc bc| + |sα| + |hkey Zf t2 l2 c2 d2 tc bc * sα| + |c0| + p + q +
      tnz l2 tc + gm + tnz l2 tc * gm + gw + |(gw : ℤ) - (tnz l2 tc : ℤ) * gm| + P +
      |((gw : ℤ) - (tnz l2 tc : ℤ) * gm) * P| + P2m1 + Av + Bv + Xv +
      Cf (if c % 2 = 0 then Av else Bv) + c + m + 2 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ l2 + 2 ^ d2 + c / 2 + n + 0 + SF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n + CF +
      t2 + l2 + c2 + d2 ≤ V)
    (h11 : x 1 11 = 1) (h12 : x 1 12 = 2) (h13 : x 1 13 = 3) (h44 : x 1 44 = 0)
    (h76 : x 1 76 = ZT) (h2 : x 1 2 = c) (h81 : x 1 81 = m) (h19 : x 1 19 = SF)
    (h58 : x 1 58 = ((2 ^ d2 : ℕ) : ℤ)) (h59 : x 1 59 = TC2) (h84 : x 1 84 = t2) (h85 : x 1 85 = l2)
    (h86 : x 1 86 = c2) (h87 : x 1 87 = d2) (h21 : x 1 21 = sα) (h22 : x 1 22 = c0)
    (h23 : x 1 23 = p) (h26 : x 1 26 = q) (h30 : x 1 30 = CF) (h34 : x 1 34 = gw)
    (h35 : x 1 35 = gm) (h36 : x 1 36 = P) (h37 : x 1 37 = P2m1) (h38 : x 1 38 = tw) :
    Sem K Wb low hdrS x (fun y =>
      y 1 2 = ((c + 1 : ℕ) : ℤ) ∧ y 1 81 = (m : ℤ) - 1 ∧ y 1 80 = ((c / 2 : ℕ) : ℤ) ∧
      y 1 17 = Xv ∧ y 1 18 = ((if c % 2 = 0 then Av else Bv : ℕ) : ℤ) ∧
      y 1 83 = ((Cf (if c % 2 = 0 then Av else Bv) * (if c % 2 = 0 then 1 else tw) : ℕ) : ℤ) ∧
      y 1 82 = 0 ∧
      (∀ t i, t ≠ 1 → t ≠ SF → y t i = x t i) ∧
      (∀ r, r ∉ hdrScr → y 1 r = x 1 r))
      (13 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 22 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
  have np : (0 : ℤ) ≤ p := by first | exact Int.natCast_nonneg _ | positivity
  have nq : (0 : ℤ) ≤ q := by first | exact Int.natCast_nonneg _ | positivity
  have nP : (0 : ℤ) ≤ P := by first | exact Int.natCast_nonneg _ | positivity
  have nP2 : (0 : ℤ) ≤ P2m1 := by first | exact Int.natCast_nonneg _ | positivity
  have ntz : (0 : ℤ) ≤ tnz l2 tc := by first | exact Int.natCast_nonneg _ | positivity
  have ngm : (0 : ℤ) ≤ gm := by first | exact Int.natCast_nonneg _ | positivity
  have ngw : (0 : ℤ) ≤ gw := by first | exact Int.natCast_nonneg _ | positivity
  have ntg : (0 : ℤ) ≤ (tnz l2 tc : ℤ) * gm := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have nX : (0 : ℤ) ≤ Xv := by first | exact Int.natCast_nonneg _ | positivity
  have hab1 := abs_nonneg (hkey Zf t2 l2 c2 d2 tc bc)
  have hab2 := abs_nonneg sα
  have hab3 := abs_nonneg (hkey Zf t2 l2 c2 d2 tc bc * sα)
  have hab4 := abs_add_le (hkey Zf t2 l2 c2 d2 tc bc * sα) c0
  have hab5 := abs_nonneg c0
  have hab6 := abs_nonneg ((gw : ℤ) - (tnz l2 tc : ℤ) * gm)
  have hab7 := abs_nonneg (((gw : ℤ) - (tnz l2 tc : ℤ) * gm) * P)
  have hK := hKV
  push_cast at hK
  have nCf := Nat.cast_nonneg (α := ℤ) (Cf (if c % 2 = 0 then Av else Bv))

  obtain ⟨a80, a3, a2, a81, a97, a67, a91, a92, a93, a94, a95, a96, a90, areg, afr⟩ :=
    hdrA_run (low := low) x h11 h12 h44
  generalize hx1 : runOps low hdrA x = x1 at a80 a3 a2 a81 a97 a67 a91 a92 a93 a94 a95 a96 a90 areg afr
  have ec : (c : ℤ) / 2 = ((c / 2 : ℕ) : ℤ) := by push_cast; rfl
  have es : (c : ℤ) % 2 = ((c % 2 : ℕ) : ℤ) := by push_cast; rfl
  refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, hdrA], ?_, hx1, by norm_num [hdrA]⟩
    fun σ₁ hσ₁ => ?_
  · simp only [hdrA, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [h2, h12, h11, h81, h44, h19, h58, h59, h84, h85, h86, h87, Nat.reduceEqDiff,
      ↓reduceIte, true_and, and_true, ec]
    clear h11 h12 h13 h44 h76 h2 h81 h19 h58 h59 h84 h85 h86 h87 h21 h22 h23 h26 h30 h34 h35 h36 h37 h38 hZf hC htc hX hA hB areg afr a80 a3 a2 a81 a97 a67 a91 a92 a93 a94 a95 a96 a90
    repeat' apply And.intro
    all_goals first
      | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
      | (apply hb; rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show 2 ^ d2 ≤ V by omega))
  rw [hσ₁]
  have xr : ∀ r, r ∉ [80, 3, 2, 81, 97, 67, 91, 92, 93, 94, 95, 96, 90] → x1 1 r = x 1 r := areg
  have hd := Sem_hd (K := K) (Wb := Wb) (low := low) n t2 l2 c2 d2 (c / 2) tc bc TC2 SF ZT 0 V
    Zmax Zf x1 hdis hn1 hn2 hSF hSFK hZT hZTK hTC hTCK dSZ
    (fun j => by rw [afr ZT j (by omega), hZf]) hZ (by rw [afr TC2 _ (by omega), htc]) htc3 hbc hVW
    (by clear * - hV; generalize 3 ^ l2 = A at hV ⊢; generalize 2 ^ d2 = B at hV ⊢
        generalize n * Zmax = C at hV ⊢; omega) (by rw [xr 11 (by decide), h11]) (by rw [xr 12 (by decide), h12])
    (by rw [xr 13 (by decide), h13]) (by rw [xr 44 (by decide), h44]) (by rw [a67, h19])
    (by rw [xr 76 (by decide), h76]) (by rw [a90, h2, ec]) (by rw [a91, h58]) (by rw [a92, h59])
    (by rw [a93, h84]) (by rw [a94, h85]) (by rw [a95, h86]) (by rw [a96, h87])
    (by rw [a97]; simp)
  refine Sem.seq' hd fun σ₂ hσ₂ => ?_
  obtain ⟨e68, e69, -, eoth, ereg⟩ := hσ₂
  have sr : ∀ r, r ∉ hdScr → σ₂ 1 r = x1 1 r := ereg
  have sv : ∀ r, r ∉ hdScr → r ∉ [80, 3, 2, 81, 97, 67, 91, 92, 93, 94, 95, 96, 90] →
      σ₂ 1 r = x 1 r := fun r a b => by rw [sr r a, xr r b]
  have s21 : σ₂ 1 21 = sα := by rw [sv 21 (by decide) (by decide), h21]
  have s22 : σ₂ 1 22 = c0 := by rw [sv 22 (by decide) (by decide), h22]
  have s23 : σ₂ 1 23 = p := by rw [sv 23 (by decide) (by decide), h23]
  have s26 : σ₂ 1 26 = q := by rw [sv 26 (by decide) (by decide), h26]
  have s30 : σ₂ 1 30 = CF := by rw [sv 30 (by decide) (by decide), h30]
  have s34 : σ₂ 1 34 = gw := by rw [sv 34 (by decide) (by decide), h34]
  have s35 : σ₂ 1 35 = gm := by rw [sv 35 (by decide) (by decide), h35]
  have s36 : σ₂ 1 36 = P := by rw [sv 36 (by decide) (by decide), h36]
  have s37 : σ₂ 1 37 = P2m1 := by rw [sv 37 (by decide) (by decide), h37]
  have s38 : σ₂ 1 38 = tw := by rw [sv 38 (by decide) (by decide), h38]
  have s11 : σ₂ 1 11 = 1 := by rw [sv 11 (by decide) (by decide), h11]
  have s44 : σ₂ 1 44 = 0 := by rw [sv 44 (by decide) (by decide), h44]
  have s3 : σ₂ 1 3 = ((c % 2 : ℕ) : ℤ) := by rw [sr 3 (by decide), a3, h2, es]
  have s2 : σ₂ 1 2 = c + 1 := by rw [sr 2 (by decide), a2, h2]
  have s81 : σ₂ 1 81 = m - 1 := by rw [sr 81 (by decide), a81, h81]
  have s80 : σ₂ 1 80 = ((c / 2 : ℕ) : ℤ) := by rw [sr 80 (by decide), a80, h2, ec]
  have e68' : σ₂ 1 68 = hkey Zf t2 l2 c2 d2 tc bc := e68
  have sC : ∀ b, σ₂ CF b = Cf b := fun b => by
    rw [eoth CF _ (by omega) (Ne.symm dSC), afr CF _ (by omega), hC]
  have hXk : (σ₂ 1 68 * σ₂ 1 21 + σ₂ 1 22) % σ₂ 1 23 = Xv := by rw [e68', s21, s22, s23]; exact hX
  have hAk : (σ₂ 1 34 - σ₂ 1 69 * σ₂ 1 35) * σ₂ 1 36 + (σ₂ 1 36 - (Xv : ℤ) / σ₂ 1 26) % σ₂ 1 36
      = Av := by rw [s34, e69, s35, s36, s26]; exact hA
  have hBk : (σ₂ 1 34 - σ₂ 1 69 * σ₂ 1 35) * σ₂ 1 36 + (σ₂ 1 37 - (Xv : ℤ) / σ₂ 1 26) % σ₂ 1 36
      = Bv := by rw [s34, e69, s35, s36, s37, s26]; exact hB
  have hs1 : c % 2 ≤ 1 := by omega
  have hbk : (Av : ℤ) + ((Bv : ℤ) - Av) * ((c % 2 : ℕ) : ℤ) =
      ((if c % 2 = 0 then Av else Bv : ℕ) : ℤ) := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> simp
  obtain ⟨ireg, ifr, i17, i18, i83, i82⟩ := hdrB_run (low := low) σ₂ CF s30 (by omega) s11 s44 Xv
    hXk Av Bv hAk hBk (c % 2) s3 _ hbk
  have hXq : (Xv : ℤ) / q ≤ Xv := Int.ediv_le_self _ nX
  have hXq0 : 0 ≤ (Xv : ℤ) / q := Int.ediv_nonneg nX nq
  have hm1 : |((P : ℤ) - (Xv : ℤ) / q) % P| ≤ V := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0; simp only [Nat.cast_zero, Int.emod_zero, zero_sub, abs_neg, abs_of_nonneg hXq0]
      linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, nCf]
    · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
      have := Int.emod_lt_of_pos ((P : ℤ) - (Xv : ℤ) / q) (by omega : (0 : ℤ) < P); linarith only [this, hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, nCf]
  have hm2 : |((P2m1 : ℤ) - (Xv : ℤ) / q) % P| ≤ V := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0; simp only [Nat.cast_zero, Int.emod_zero]
      rw [abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, nCf]
    · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
      have := Int.emod_lt_of_pos ((P2m1 : ℤ) - (Xv : ℤ) / q) (by omega : (0 : ℤ) < P); linarith only [this, hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, nCf]
  have hAB : (Av : ℤ) + Bv ≤ V := by linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, nCf]
  refine ⟨by simp [Op.regs, hdrB], hdrB_ok σ₂ CF s30 (by omega) hCFK s11 s44 Xv hXk Av Bv hAk hBk
      (c % 2) s3 hs1 _ hbk tw s38 htw _ (by rw [sC]) V hb
      (by rw [e68']; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [e68', s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [e68', s21, s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s23, abs_of_nonneg np]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf] : (Xv : ℤ) ≤ V))
      (by rw [s26, abs_of_nonneg nq]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [e69, abs_of_nonneg ntz]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s35, abs_of_nonneg ngm]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [e69, s35, abs_of_nonneg ntg]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s34, abs_of_nonneg ngw]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [s34, e69, s35]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s36, abs_of_nonneg nP]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [s34, e69, s35, s36]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s26, abs_of_nonneg hXq0]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s36, s26, abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [s36, s26]; exact hm1)
      (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf] : (Av : ℤ) ≤ V))
      (by rw [s37, abs_of_nonneg nP2]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf])
      (by rw [s37, s26, abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf]) (by rw [s37, s36, s26]; exact hm2)
      (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf] : (Bv : ℤ) ≤ V)) (by omega)
      (by exact_mod_cast hAB) (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntg, nX, hXq, hXq0, hAB, nCf] :
        ((Cf (if c % 2 = 0 then Av else Bv) : ℕ) : ℤ) ≤ V)) (by omega), ?_, by norm_num [hdrB]⟩
  have xr2 : ∀ r, r ∉ [17, 25, 27, 29, 31, 18, 83, 40, 4, 82] → runOps low hdrB σ₂ 1 r = σ₂ 1 r :=
    ireg
  refine ⟨by rw [xr2 2 (by decide), s2]; push_cast; ring, by rw [xr2 81 (by decide), s81],
    by rw [xr2 80 (by decide), s80], i17, i18, ?_, i82, fun t i ht hs => ?_, fun r hr => ?_⟩
  · rw [i83, sC, s38]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  · rw [ifr t i ht, eoth t i ht hs, afr t i ht]
  · have h1 : r ∉ [17, 25, 27, 29, 31, 18, 83, 40, 4, 82] := fun h => hr ((by decide : ([17, 25, 27, 29, 31, 18, 83, 40, 4, 82] : List ℕ) ⊆ hdrScr) h)
    have h2 : r ∉ hdScr := fun h => hr ((by decide : hdScr ⊆ hdrScr) h)
    have h3 : r ∉ [80, 3, 2, 81, 97, 67, 91, 92, 93, 94, 95, 96, 90] := fun h => hr ((by decide : ([80, 3, 2, 81, 97, 67, 91, 92, 93, 94, 95, 96, 90] : List ℕ) ⊆ hdrScr) h)
    rw [xr2 r h1, sv r h2 h3]

end COL
end VM
end SubsetSumPartialMatch.SubsetSum


