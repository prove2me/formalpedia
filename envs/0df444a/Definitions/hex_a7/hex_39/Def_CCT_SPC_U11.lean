-- Prove2me | Definitions.hex_a7.hex_39.Def_CCT_SPC_U11
-- name    : CCT_SPC_U11
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:11:35.866979+00:00
-- url     : https://prove2.me/theorems/a739197e-5f12-540e-914c-842850264907
-- title:
--   Schedule-and-packing word program, support unit 11
-- statement:
--   Support unit 11 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPL16`, `SPL17`, `SPL18`, `SPL19`, `SPL`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_e9.hex_8b.Def_CCT_SPC_U10

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def splCpRest : HS := seqs [.setc ChenCapacityTerminals.Exact.SPI.vZ 0, .aset aL0 ChenCapacityTerminals.Exact.SPI.vZ vLEN, .setc vNX 0, .setc vCC 0, .setc vSA 0,
  .setc vSB 0, .setc vOC 0, .sub vOC vOC vLEN]

def splCopyC (N : ℕ) : ℕ :=
  cC 1 + (2 + (N * (wcostI splCpB + 7) + 10 + wcostI splCpRest))

def SplCpI (C : ISt) (N : ℕ) (k : ℕ) (tr : List IntegerQuery) (B : ISt) : Prop :=
  tr = [] ∧ B.e = C.e ∧ (∀ t, t ≠ aL0 → B.a t = C.a t) ∧
  (∀ x : Fin NV, 56 ≤ x.val → B.v x = C.v x) ∧ B.v vLEN = N ∧
  ∀ j < k, B.a aL0 (2 + j) = C.a aL1 j

theorem spl_L0At_of {C D : ISt} {nx : List INode} (hS : SplSame C D)
    (h0 : D.a aL0 0 = nx.length) (ha : ∀ i < nx.length, D.a aL0 (2 + i) = C.a aL1 i)
    (hn : NodesAt C aL1 nx) : L0At D nx := by
  refine ⟨h0, fun i hi => ?_⟩
  obtain ⟨p1, p2, p3⟩ := hn i hi
  rw [ha i hi]
  exact ⟨p1, by rw [spl_same_fp hS]; exact p2, spl_nodeAt_e (fun j _ => by rw [hS.1]) p2 p3⟩

theorem spl_copy (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q)
    (C : ISt) (nx : List INode) (hnx : C.v vNX = nx.length) (hnodes : NodesAt C aL1 nx)
    (hlen : nx.length ≤ Q) :
    XR W O splCopy C (splCopyC nx.length) (fun tr D => tr = [] ∧ SplSame C D ∧ L0At D nx ∧
      D.v vOC = -(nx.length : ℤ) ∧ D.v vCC = 0 ∧ D.v vSA = 0 ∧ D.v vSB = 0 ∧ D.v vNX = 0 ∧
      ∀ t, t ≠ aL0 → D.a t = C.a t) := by
  set N := nx.length
  unfold splCopy splCopyC
  refine XR.seqs_cons0 (spi_setc ChenCapacityTerminals.Exact.SPI.vONE 1 C) (fun C1 hC1 => ?_)
  refine XR.seqs_cons0 (spi_mov vLEN vNX C1) (fun C2 hC2 => ?_)
  subst hC1 hC2
  have hN : (N : ℤ) ≤ 2 ^ (W - 1) := le_of_lt (spl_lt hQ (by omega))
  have hfor := spi_hfor' (O := O) hW vJ vJC vLEN ChenCapacityTerminals.Exact.SPI.vONE (by decide) (by decide) (by decide) (by decide)
    (by decide) splCpB N hN (wcostI splCpB) (SplCpI C N)
    ((C.setv ChenCapacityTerminals.Exact.SPI.vONE 1).setv vLEN ((C.setv ChenCapacityTerminals.Exact.SPI.vONE 1).v vNX))
    (by simp [vLEN, vNX, ChenCapacityTerminals.Exact.SPI.vONE] at hnx ⊢; exact hnx) (by simp [vLEN, ChenCapacityTerminals.Exact.SPI.vONE])
    (fun k tr B w h => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨⟨h1, h2, h3, fun x hx => ?_, by simpa [vJ, vLEN] using h5, h6⟩,
        ⟨h1, h2, h3, fun x hx => ?_, by simpa [vJC, vLEN] using h5, h6⟩⟩
      · have : x ≠ vJ := by intro q; subst q; revert hx; decide
        simp [this, h4 x hx]
      · have : x ≠ vJC := by intro q; subst q; revert hx; decide
        simp [this, h4 x hx])
    ⟨rfl, rfl, fun t _ => rfl, fun x hx => by
      have h1 : x ≠ ChenCapacityTerminals.Exact.SPI.vONE := by intro q; subst q; revert hx; decide
      have h2 : x ≠ vLEN := by intro q; subst q; revert hx; decide
      simp [h1, h2], by simp [vLEN, vNX, ChenCapacityTerminals.Exact.SPI.vONE] at hnx ⊢; exact hnx, fun j hj => absurd hj (by omega)⟩
    (fun k hk tr B hB hi hc ho => by
      refine XR.mono (spi_wp_ok hW splCpB (fun B' => SplCpI C N (k + 1) tr B' ∧ B'.v vJ = k ∧
        B'.v vJC = (k : ℤ) - N ∧ B'.v ChenCapacityTerminals.Exact.SPI.vONE = 1) B ?_) le_rfl
        (fun tr' B' h => by obtain ⟨rfl, h⟩ := h; rw [List.append_nil]; exact h)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
      simp only [vJ, vJC, ChenCapacityTerminals.Exact.SPI.vONE] at hi hc ho
      simp only [splCpB, seqs, wpI, ISt.setv_v, ISt.seta_v, vY, vJ, ChenCapacityTerminals.Exact.SPI.vX, vJC, ChenCapacityTerminals.Exact.SPI.vONE,
        Fin.reduceEq, if_true, if_false, Fin.isValue, hi, hc, ho]
      have e1 : ((k : ℤ)).toNat = k := by simp
      have e2 : ((2 : ℤ) + k).toNat = 2 + k := by omega
      simp only [e1, e2]
      refine ⟨by omega, spl_win hQ (by omega) hQ1, by omega, spl_win hQ (by omega) hQ1, ?_, ?_, ?_, ?_⟩
      · refine ⟨by rw [h1], by rw [← h2]; rfl, fun t ht => ?_, fun x hx => ?_, ?_, fun j hj => ?_⟩
        · funext l; simp [ht, h3 t ht]
        · have q1 : x ≠ 14 := by intro q; subst q; revert hx; decide
          have q2 : x ≠ 13 := by intro q; subst q; revert hx; decide
          simp [q1, q2, h4 x hx]
        · simp [vLEN]; simpa [vLEN] using h5
        · simp only [ISt.seta_a, ISt.setv_a]
          by_cases hj' : j = k
          · subst hj'; simp [h3 aL1 (by decide)]
          · rw [if_neg (by omega)]; exact h6 j (by omega)
      · simp
      · simp
      · simp)
  refine XR.seqs_cons hfor (fun tr3 C3 hC3 => ?_)
  obtain ⟨rfl, h2, h3, h4, h5, h6⟩ := hC3
  have hfp3 : fpOf C3 = fpOf C := by unfold fpOf; rw [h4 gFP (by decide)]
  refine XR.mono (spi_wp_ok hW splCpRest (fun D => SplSame C D ∧ L0At D nx ∧
      D.v vOC = -(nx.length : ℤ) ∧ D.v vCC = 0 ∧ D.v vSA = 0 ∧ D.v vSB = 0 ∧ D.v vNX = 0 ∧
      ∀ t, t ≠ aL0 → D.a t = C.a t) C3 ?_) le_rfl (fun tr B h => by
        obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩)
  simp only [vLEN] at h5
  simp only [splCpRest, seqs, wpI, ISt.setv_v, ISt.seta_v, ISt.setv_a, ISt.seta_e,
    ChenCapacityTerminals.Exact.SPI.vZ, vLEN, vNX, vCC, vSA, vSB, vOC, Fin.reduceEq, if_true, if_false, Fin.isValue, h5]
  have hS3 : SplSame C C3 := ⟨h2, h4, fun t ht _ _ => h3 t ht⟩
  refine ⟨le_rfl, spl_win hQ (by omega) hQ1, ?_, spl_L0At_of ?_ (by simp [N]) (fun i hi => ?_) hnodes,
    by simp [N], trivial, trivial, trivial, trivial, fun t ht => ?_⟩
  · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
    exact hS3
  · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
    exact hS3
  · simp; rw [h6 i hi]
  · funext l; simp [ht, h3 t ht]

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def SplLvPre (G : IntegerInput) (r L : ℕ) (lvl : List INode) (cb0 : ℕ × List ℕ) (A : ISt) : Prop :=
  L0At A lvl ∧ A.v vCC = 0 ∧ A.v vSA = 0 ∧ A.v vSB = 0 ∧ A.v vNX = 0 ∧ IncAt A cb0 ∧
  GpAt A G r ∧ Fresh A ∧ A.v gL = L

def SplLvPost (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB : ℕ)
    (lvl : List INode) (cb0 : ℕ × List ℕ) (A : ISt) (tr : List IntegerQuery) (D : ISt) : Prop :=
  tr = (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).trace ∧
  SplLvPre G r L (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next
    (bestOf cb0 (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).cands) D ∧
  D.v vOC = -((levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length : ℤ) ∧
  ChenCapacityTerminals.Exact.SPI.Keep A D ∧ (∀ j < fpOf A, D.e j = A.e j) ∧ D.a aA = A.a aA ∧
  fpOf D ≤ fpOf A + cB * splLW (2 * L) G.n (msz (prepG G r)) lvl

def splLvC (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB : ℕ)
    (lvl : List INode) : ℕ :=
  wcostI splLvStart + (splMu G r L cB lvl 0 ⟨[], 0, 0, []⟩ + 5 +
    (cC 0 + (1 + (cB * splLW (2 * L) G.n (msz (prepG G r)) lvl + 5 + 0)) +
    (splCopyC (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length + 0)))

theorem spl_level {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) {lvl : List INode} {cb0 : ℕ × List ℕ} (A : ISt)
    (hpre : SplLvPre G r L lvl cb0 A)
    (hwf : ∀ nd ∈ lvl, splNWF (prepG G r) (2 * L) nd)
    (hnx : (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length ≤ fpOf A)
    (hlen : lvl.length ≤ fpOf A) (hcb : cb0.1 ≤ tcap G)
    (hF : fpOf A + cB * splLW (2 * L) G.n (msz (prepG G r)) lvl ≤ FPM) :
    XR W O (splLevel blk) A (splLvC O G r L cB lvl) (SplLvPost O G r L cB lvl cb0 A) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  have hQ1 : 1 ≤ splQB G FPM := by unfold splQB; omega
  obtain ⟨hL0, hcc, hsa, hsb, hnx0, hinc, hgp, hfr, hgl⟩ := hpre
  set F := fpOf A + cB * splLW (2 * L) G.n (msz (prepG G r)) lvl with hFdef
  have LV : SplLv O G r L A lvl cb0 F FPM := ⟨hwf, hnx, hlen, hF, hcb⟩
  unfold splLevel splLvC
  have hwp : wpI W splLvStart (fun B => SplSame A B ∧ L0At B lvl ∧ B.a aL0 1 = 0 ∧
      B.v ChenCapacityTerminals.Exact.SPI.vC = -(lvl.length : ℤ) ∧ B.v vCC = 0 ∧ B.v vSA = 0 ∧ B.v vSB = 0 ∧ B.v vNX = 0 ∧
      B.a aL1 = A.a aL1) A := by
    have h0 := hL0.1
    simp only [vCC, vSA, vSB, vNX] at hcc hsa hsb hnx0
    simp only [splLvStart, seqs, wpI, ISt.setv_v, ISt.seta_v, ISt.setv_a, ChenCapacityTerminals.Exact.SPI.vONE, ChenCapacityTerminals.Exact.SPI.vZ, vLEN, vI, ChenCapacityTerminals.Exact.SPI.vC,
      vCC, vSA, vSB, vNX, Fin.reduceEq, if_true, if_false, Fin.isValue, hcc, hsa, hsb, hnx0]
    simp only [Int.toNat_zero, Int.toNat_one, h0]
    refine ⟨le_rfl, spl_win hQ (by omega) hQ1, by norm_num, spl_win hQ (by omega) hQ1, ?_, ?_, ?_,
      by ring, trivial, trivial, trivial, trivial, ?_⟩
    · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
      exact spl_same_refl A
    · exact spl_L0At_tr (by unfold fpOf; simp [gFP]) (fun j _ => by simp)
        (fun k hk => by simp [ISt.seta_a, Ne.symm hk, hk]) hL0
    · simp
    · funext l; simp [aL1, aL0]
  refine XR.seqs_cons (spi_wp_ok hW splLvStart _ A hwp) (fun tr1 B hB => ?_)
  obtain ⟨rfl, hS, bL0, ba1, bC, bcc, bsa, bsb, bnx, baL1⟩ := hB
  have hfpB := spl_same_fp hS
  have hI : NInv O G r L cB A lvl cb0 F 0 ⟨[], 0, 0, []⟩ [] B := by
    refine ⟨Nat.zero_le _, by simp [splBlocks, pack], rfl, by simpa using bcc, by simpa using bsa,
      by simpa using bsb, fun i hi => by simp at hi, by simpa using bnx, fun i hi => by simp at hi,
      by simpa [bestOf] using spl_same_IncAt hS hinc, spl_same_GpAt hS hgp, spl_same_Fresh hS hfr,
      by rw [hS.2.1 gL (by decide)]; exact hgl, spl_same_keep hS, fun j _ => by rw [hS.1],
      hS.2.2 aA (by decide) (by decide) (by decide), bL0, by simpa using ba1, by simpa using bC,
      fun p hp => by simp at hp, by have := E.hr; simp; omega,
      by unfold msz; simp only [prepG]; have := E.hr; omega, by simp, ?_⟩
    rw [hfpB]; simp [splLW, splBlocks, pack, hFdef]
  refine XR.seqs_cons (spl_nodes E LV 0 ⟨[], 0, 0, []⟩ B [] hI) (fun tr2 B2 hB2 => ?_)
  obtain ⟨s', hI2⟩ := hB2
  have hmu : splFinMu G r L cB s' ≤ cB * splLW (2 * L) G.n (msz (prepG G r)) lvl := by
    have ipk := hI2.2.1
    simp only [List.drop_length, splPairs, List.flatMap_nil] at ipk
    unfold splFinMu splLW; rw [ipk]
    apply Nat.mul_le_mul_left
    simp
  refine XR.seqs_cons (XR.mono (spl_fin E LV s' B2 ([] ++ tr2) hI2) (by omega) (fun _ _ h => h))
    (fun tr3 C hC => ?_)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hC
  have hlo := spl_levelOut O (2 * L) G.n (msz (prepG G r)) lvl
  rw [← hlo.2.2] at c2 c3
  have hnxQ : (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length ≤ splQB G FPM := by
    unfold splQB; omega
  refine XR.seqs_cons (spl_copy hW hQ hQ1 C _ c2 c3 hnxQ) (fun tr4 D hD => XR.skip' ?_)
  obtain ⟨rfl, hSD, d1, d2, d3, d4, d5, d6, -⟩ := hD
  have hfpD := spl_same_fp hSD
  have haD : D.a aA = A.a aA := by rw [hSD.2.2 aA (by decide) (by decide) (by decide)]; exact c10
  refine ⟨?_, ⟨d1, d3, d4, d5, d6, ?_, spl_same_GpAt hSD c5, spl_same_Fresh hSD c6,
    by rw [hSD.2.1 gL (by decide)]; exact c7⟩, d2, spl_keep_trans c8 (spl_same_keep hSD),
    fun j hj => by rw [hSD.1]; exact c9 j hj, haD, by rw [hfpD]; exact c11⟩
  · simp only [List.nil_append, List.append_nil] at c1 ⊢; rw [c1, hlo.1]
  · rw [hlo.2.1]; exact spl_same_IncAt hSD c4

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def splK : ℕ := wcostI splLvStart + cC 0 + cC 1 + wcostI splCpB + wcostI splCpRest + 40

theorem spl_mu0 (G : IntegerInput) (r L cB : ℕ) (lvl : List INode) :
    splMu G r L cB lvl 0 ⟨[], 0, 0, []⟩ = (lvl.map (splNC splCN 16)).sum +
      cB * splLW (2 * L) G.n (msz (prepG G r)) lvl := by
  simp [splMu, splLW, splBlocks, pack]

theorem spl_lvC_le (G : IntegerInput) (r L cB : ℕ) (lvl : List INode) :
    splLvC O G r L cB lvl + 5 ≤ (lvl.map (splNC splCN 16)).sum +
      2 * cB * splLW (2 * L) G.n (msz (prepG G r)) lvl +
      splK * ((levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length + 1) := by
  unfold splLvC splCopyC
  rw [spl_mu0]
  generalize (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length = N
  generalize splLW (2 * L) G.n (msz (prepG G r)) lvl = X
  have h1 : N * (wcostI splCpB + 7) ≤ N * splK := Nat.mul_le_mul_left _ (by unfold splK; omega)
  have h2 : 2 * cB * X = cB * X + cB * X := by ring
  have h3 : splK * (N + 1) = N * splK + splK := by ring
  rw [h2, h3]
  unfold splK at h1 ⊢
  omega

theorem spl_init (hW : 1 ≤ W) {Q : ℕ} (hQ : 2 ^ 20 * Q < 2 ^ (W - 1)) (hQ1 : 1 ≤ Q)
    (A : ISt) (nd : INode) (h0 : 0 ≤ A.a aG sP0) (h1 : (A.a aG sP0).toNat + nodeSz nd ≤ fpOf A)
    (h2 : NodeAtI A (A.a aG sP0).toNat nd) :
    XR W O splInit A (wcostI splInit) (fun tr B => tr = [] ∧ SplSame A B ∧ L0At B [nd] ∧
      B.v vOC = -1 ∧ B.v vCC = 0 ∧ B.v vSA = 0 ∧ B.v vSB = 0 ∧ B.v vNX = 0) := by
  refine spi_wp_ok hW splInit _ A ?_
  simp only [sP0] at h0 h1 h2
  simp only [splInit, seqs, wpI, ISt.setv_v, ISt.seta_v, ISt.setv_a, ChenCapacityTerminals.Exact.SPI.vONE, ChenCapacityTerminals.Exact.SPI.vZ, vS, vY, ChenCapacityTerminals.Exact.SPI.vX, vOC,
    vCC, vSA, vSB, vNX, Fin.reduceEq, if_true, if_false, Fin.isValue, Int.toNat_zero]
  have e6 : ((6 : ℤ)).toNat = 6 := rfl
  have e2 : ((2 : ℤ)).toNat = 2 := rfl
  simp only [e6, e2]
  have key2 : ∀ B : ISt, SplSame A B → B.a aL0 0 = 1 → B.a aL0 2 = A.a aG 6 → L0At B [nd] := by
    intro B hS hb0 hb2
    refine ⟨by simpa using hb0, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rw [show 2 + 0 = 2 from rfl, hb2]
    exact ⟨h0, by rw [spl_same_fp hS]; exact h1, spl_nodeAt_e (fun j _ => by rw [hS.1]) h1 h2⟩
  refine ⟨le_rfl, spl_win hQ (by omega) hQ1, by norm_num, spl_win hQ (by omega) hQ1, by norm_num,
    spl_win hQ (by omega) hQ1, ?_, key2 _ ?_ (by simp [ISt.seta_a]) (by simp [ISt.seta_a]),
    by simp, by simp, by simp, by simp, by simp⟩ <;>
  · repeat (first | apply spl_same_setv _ _ (by decide) | apply spl_same_seta _ _ _ (by decide))
    exact spl_same_refl A

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def SplOInv (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB : ℕ) (A0 : ISt)
    (FPM : ℕ) (tot : List IntegerQuery × List (ℕ × List ℕ)) (c0 : ℕ × List ℕ)
    (g : ℕ × List INode × (ℕ × List ℕ)) (tr : List IntegerQuery) (B : ISt) : Prop :=
  SplLvPre G r L g.2.1 g.2.2 B ∧ B.v vOC = -(g.2.1.length : ℤ) ∧
  tr ++ (batchGo O (2 * L) G.n (msz (prepG G r)) g.1 g.2.1).1 = tot.1 ∧
  bestOf g.2.2 (batchGo O (2 * L) G.n (msz (prepG G r)) g.1 g.2.1).2 = bestOf c0 tot.2 ∧
  (∀ nd ∈ g.2.1, nd.J ≠ [] ∧ nd.J.length ≤ g.1) ∧
  (∀ l ∈ levels O (2 * L) G.n (msz (prepG G r)) g.1 g.2.1, ∀ nd ∈ l,
    splNWF (prepG G r) (2 * L) nd) ∧
  splJs g.2.1 ≤ fpOf B ∧
  fpOf B + cB * splBud O (2 * L) G.n (msz (prepG G r)) g.1 g.2.1 ≤ FPM ∧
  g.2.2.1 ≤ tcap G ∧
  ChenCapacityTerminals.Exact.SPI.Keep A0 B ∧ (∀ j < fpOf A0, B.e j = A0.e j) ∧ B.a aA = A0.a aA

def splOMu (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L cB : ℕ)
    (g : ℕ × List INode × (ℕ × List ℕ)) : ℕ :=
  splPot O (2 * L) G.n (msz (prepG G r)) splCN 16 (2 * cB) splK g.1 g.2.1

theorem spl_outer {G : IntegerInput} {r L : ℕ} {blk : HS} {cB FPM : ℕ}
    (E : SplEnv W O G r L blk cB FPM) (A0 : ISt) (tot : List IntegerQuery × List (ℕ × List ℕ))
    (c0 : ℕ × List ℕ) (g : ℕ × List INode × (ℕ × List ℕ)) (tr : List IntegerQuery) (B : ISt)
    (hI : SplOInv O G r L cB A0 FPM tot c0 g tr B) :
    XR W O (.loop vOC (splLevel blk)) B (splOMu O G r L cB g + 5) (fun tr' B' =>
      tr ++ tr' = tot.1 ∧ IncAt B' (bestOf c0 tot.2) ∧ GpAt B' G r ∧ Fresh B' ∧ fpOf B' ≤ FPM ∧
      ChenCapacityTerminals.Exact.SPI.Keep A0 B' ∧ (∀ j < fpOf A0, B'.e j = A0.e j) ∧ B'.a aA = A0.a aA) := by
  have hW := E.hW
  have hQ := spl_valB_Q32 E.hV
  have h := spl_loop_ghost (O := O) hW vOC (splLevel blk) (SplOInv O G r L cB A0 FPM tot c0)
    (splOMu O G r L cB)
    (fun g tr B hB => by
      obtain ⟨-, hoc, -, -, hJ, -, hjs, hfp, -⟩ := hB
      have := spl_len_le_Js g.2.1 (fun nd hnd => (hJ nd hnd).1)
      rw [hoc]; exact spl_inR hQ (by unfold splQB; omega) (by unfold splQB; omega))
    (fun g tr B hB hlt => by
      obtain ⟨f, lvl, cb⟩ := g
      obtain ⟨ipre, ioc, itr, ibest, iJ, iwf, ijs, ifp, icb, ikeep, ie, iaA⟩ := hB
      simp only at ipre ioc itr ibest iJ iwf ijs ifp icb
      have hne : lvl ≠ [] := by
        intro h; rw [h] at ioc; simp at ioc; rw [ioc] at hlt; exact lt_irrefl _ hlt
      obtain ⟨nd0, hnd0⟩ := List.exists_mem_of_ne_nil lvl hne
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := by
        have := iJ nd0 hnd0
        have : 1 ≤ nd0.J.length := List.length_pos_iff.2 this.1
        exact ⟨f - 1, by omega⟩
      have hlv : levels O (2 * L) G.n (msz (prepG G r)) (f' + 1) lvl = lvl :: levels O (2 * L) G.n (msz (prepG G r)) f'
          (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next := by simp [levels, hne]
      have hbud : splBud O (2 * L) G.n (msz (prepG G r)) (f' + 1) lvl = splLW (2 * L) G.n (msz (prepG G r)) lvl +
          splBud O (2 * L) G.n (msz (prepG G r)) f' (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next := by simp [splBud, hne]
      have hbg : batchGo O (2 * L) G.n (msz (prepG G r)) (f' + 1) lvl = ((levelOut O (2 * L) G.n (msz (prepG G r)) lvl).trace ++
          (batchGo O (2 * L) G.n (msz (prepG G r)) f' (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next).1,
          (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).cands ++
          (batchGo O (2 * L) G.n (msz (prepG G r)) f' (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next).2) := by simp [batchGo, hne]
      have hpot : splPot O (2 * L) G.n (msz (prepG G r)) splCN 16 (2 * cB) splK (f' + 1) lvl =
          (lvl.map (splNC splCN 16)).sum + 2 * cB * splLW (2 * L) G.n (msz (prepG G r)) lvl +
          splK * ((levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next.length + 1) +
          splPot O (2 * L) G.n (msz (prepG G r)) splCN 16 (2 * cB) splK f' (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next := by
        simp [splPot, hne]
      have hnp := spl_next_props O (2 * L) G.n (msz (prepG G r)) lvl
      have hlen1 := spl_len_le_Js lvl (fun nd hnd => (iJ nd hnd).1)
      have hlen2 := spl_len_le_Js _ (fun nd hnd => (hnp.1 nd hnd).1)
      rw [hbud, Nat.mul_add] at ifp
      have hlvl := spl_level (lvl := lvl) (cb0 := cb) E B ipre
        (iwf lvl (by rw [hlv]; exact List.mem_cons_self)) (by have := hnp.2; omega) (by omega) icb
        (by omega)
      refine ⟨_, XR.mono hlvl le_rfl (fun tr' D hD => ?_)⟩
      obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hD
      refine ⟨(f', (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).next, bestOf cb (levelOut O (2 * L) G.n (msz (prepG G r)) lvl).cands),
        ⟨d2, d3, ?_, ?_, ?_, fun l hl => iwf l (by rw [hlv]; exact List.mem_cons_of_mem _ hl),
        ?_, ?_, le_trans (spl_bestOf_le _ _) icb, spl_keep_trans ikeep d4,
        fun j hj => by rw [d5 j (by have := ikeep.1; omega)]; exact ie j hj,
        by rw [d6]; exact iaA⟩, ?_⟩
      · rw [List.append_assoc, d1]; rw [hbg] at itr; exact itr
      · rw [← spl_bestOf_append]; rw [hbg] at ibest; exact ibest
      · intro nd hnd
        obtain ⟨h1, nd1, hnd1, -, h3⟩ := hnp.1 nd hnd
        exact ⟨h1, by have := (iJ nd1 hnd1).2; omega⟩
      · dsimp only; have := hnp.2; have := d4.1; omega
      · dsimp only; have := d4.1; omega
      · have hc := spl_lvC_le (O := O) G r L cB lvl
        simp only [splOMu]
        rw [hpot]
        omega)
  refine XR.mono (h g tr B hI) le_rfl (fun tr' B' hB' => ?_)
  obtain ⟨⟨f, lvl, cb⟩, hI', hge⟩ := hB'
  obtain ⟨ipre, ioc, itr, ibest, -, -, -, ifp, -, ikeep, ie, iaA⟩ := hI'
  simp only at ipre ioc itr ibest ifp
  have hnil : lvl = [] := by
    rw [ioc] at hge
    have : lvl.length = 0 := by omega
    exact List.length_eq_zero_iff.1 this
  subst hnil
  have hbg : batchGo O (2 * L) G.n (msz (prepG G r)) f [] = ([], []) := by
    cases f <;> simp [batchGo]
  rw [hbg] at itr ibest
  simp only [List.append_nil] at itr
  obtain ⟨-, -, -, -, -, pinc, pgp, pfr, -⟩ := ipre
  refine ⟨itr, ?_, pgp, pfr, by omega, ikeep, ie, iaA⟩
  rw [← ibest]; simpa [bestOf] using pinc

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spl_clog_le (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2 * x + 1 := by
  rcases Nat.lt_or_ge 1 x with hx | hx
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx
    have h2 := Nat.clog_pos (b := 2) (by norm_num) hx
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨Nat.clog 2 x - 1, by omega⟩
    rw [hc] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  · rw [Nat.clog_of_right_le_one hx]; omega

theorem spl_W_pos {W : ℕ} {G : IntegerInput} {F : ℕ} (h : ValB W G F) : 1 ≤ W := by
  by_contra hW
  have h0 : W = 0 := by omega
  subst h0
  unfold ValB at h
  have h1 : 2 ^ 20 ≤ 2 ^ 20 * (F + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  simp at h

theorem spl_final (blk : HS) (hB : BlockSpec blk) (hW : BatchNodesWF) (_hV : BatchValid) :
    BatchSpec (batchProg blk) := by
  obtain ⟨cB, hE⟩ := spl_env_of_block hB
  refine ⟨2 * (splCN + 16 + 2 * cB + 2 * splK) + 2 * cB + wcostI splInit + 5,
    fun W O G r L D S Jl c0 A hG hr _hreach hyp hgp hfr hgl hinc hcb0 hp0 hpsz hnode hLs hVB => ?_⟩
  have hwf := hW O (prepG G r) r S Jl L D hyp
  have hk : ∀ l ∈ levels O (2 * L) G.n (msz (prepG G r)) (Jl.length + 1) [bRoot (prepG G r) r S Jl],
      ∀ nd ∈ l, 1 ≤ nd.k := fun l hl nd hnd => by have := (hwf l hl nd hnd).2.1; omega
  have hbud := spl_bud_le O (2 * L) G.n (msz (prepG G r)) (Jl.length + 1)
    [bRoot (prepG G r) r S Jl] hk
  have hpot := spl_pot_le O (2 * L) G.n (msz (prepG G r)) splCN 16 (2 * cB) splK (Jl.length + 1)
    [bRoot (prepG G r) r S Jl]
  have htot : batchGo O (2 * L) G.n (msz (prepG G r)) (Jl.length + 1) [bRoot (prepG G r) r S Jl] =
      batchRes O (prepG G r) r S Jl L := rfl
  rw [htot] at hbud
  generalize hP : splPot O (2 * L) G.n (msz (prepG G r)) splCN 16 (2 * cB) splK (Jl.length + 1)
    [bRoot (prepG G r) r S Jl] = P at hpot
  generalize hBd : splBud O (2 * L) G.n (msz (prepG G r)) (Jl.length + 1)
    [bRoot (prepG G r) r S Jl] = Bd at hpot hbud
  generalize hfv : flowVolume (batchRes O (prepG G r) r S Jl L).1 = fv at hbud hVB ⊢
  generalize hln : (batchRes O (prepG G r) r S Jl L).1.length = ln at hbud hVB ⊢
  set C1 := splCN + 16 + 2 * cB + 2 * splK
  set X := fv + ln + msz (prepG G r) + 1
  have hX1 : 1 ≤ X := by omega
  have hBX : Bd ≤ 2 * X := by omega
  have hPX : P ≤ 2 * C1 * X := by
    calc P ≤ C1 * Bd := hpot
      _ ≤ C1 * (2 * X) := Nat.mul_le_mul_left _ hBX
      _ = 2 * C1 * X := by ring
  have hcBX : cB * Bd ≤ 2 * cB * X := by
    calc cB * Bd ≤ cB * (2 * X) := Nat.mul_le_mul_left _ hBX
      _ = 2 * cB * X := by ring
  have hcX : (2 * C1 + 2 * cB + wcostI splInit + 5) * X =
      2 * C1 * X + 2 * cB * X + (wcostI splInit + 5) * X := by ring
  have hwX : wcostI splInit + 5 ≤ (wcostI splInit + 5) * X := Nat.le_mul_of_pos_right _ hX1
  set FPM := fpOf A + cB * Bd
  have hFPM : FPM ≤ fpOf A + (2 * C1 + 2 * cB + wcostI splInit + 5) * X := by
    rw [hcX]; omega
  have hVF : ValB W G FPM := spl_valB_mono hVB hFPM
  have hW1 : 1 ≤ W := spl_W_pos hVF
  have hL2 : L ≤ 2 * tcap G + 1 := by
    have h1 := spl_clog_le (tcap (prepG G r))
    have h2 := SPP.spp_tcap G r
    unfold nScales at hLs
    omega
  have E := hE W O G r L FPM hW1 hG hr hyp.1 hyp.2.2.1 hL2 hVF
  have hQ := spl_valB_Q32 hVF
  have hQ1 : 1 ≤ splQB G FPM := by unfold splQB; omega
  refine XR.mono (c := wcostI splInit + ((splOMu O G r L cB (Jl.length + 1,
    [bRoot (prepG G r) r S Jl], c0) + 5) + 0)) (P := fun tr A' => [] ++ tr =
      (batchRes O (prepG G r) r S Jl L).1 ∧ IncAt A' (bestOf c0 (batchRes O (prepG G r) r S Jl L).2) ∧
      GpAt A' G r ∧ Fresh A' ∧ fpOf A' ≤ FPM ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ (∀ j < fpOf A, A'.e j = A.e j) ∧
      A'.a aA = A.a aA) ?_ ?_ ?_
  · unfold batchProg
    refine XR.seqs_cons (spl_init hW1 hQ hQ1 A _ hp0 hpsz hnode) (fun tr1 B0 hB0 => ?_)
    obtain ⟨rfl, hS, b1, b2, b3, b4, b5, b6⟩ := hB0
    have hfpB := spl_same_fp hS
    have hroot := hwf [bRoot (prepG G r) r S Jl] (by simp [levels])
      (bRoot (prepG G r) r S Jl) List.mem_cons_self
    have hI : SplOInv O G r L cB A FPM (batchRes O (prepG G r) r S Jl L) c0
        (Jl.length + 1, [bRoot (prepG G r) r S Jl], c0) [] B0 := by
      refine ⟨⟨b1, b3, b4, b5, b6, spl_same_IncAt hS hinc, spl_same_GpAt hS hgp,
        spl_same_Fresh hS hfr, by rw [hS.2.1 gL (by decide)]; exact hgl⟩, by simpa using b2, rfl, rfl,
        ?_, hwf, ?_, ?_, hcb0, spl_same_keep hS, fun j _ => by rw [hS.1],
        hS.2.2 aA (by decide) (by decide) (by decide)⟩
      · intro nd hnd
        simp only [List.mem_singleton] at hnd
        subst hnd
        refine ⟨hroot.1, ?_⟩
        have := spl_child_J (gNode (prepG G r) r) Jl (regionS (prepG G r).n r S)
        unfold bRoot; dsimp only; omega
      · simp only [splJs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hfpB]; unfold nodeSz at hpsz; omega
      · dsimp only; rw [hfpB, hBd]
    refine XR.seqs_cons (spl_outer E A _ c0 _ [] B0 hI) (fun tr2 B' hB' => XR.skip' ?_)
    simp only [List.append_nil, List.nil_append] at hB' ⊢; exact hB'
  · simp only [splOMu]
    rw [hP, hcX]
    omega
  · intro tr A' h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨by simpa using h1, h6, h4, by omega, h7, h8, h2⟩

end ChenCapacityTerminals.Exact.SPI


end


