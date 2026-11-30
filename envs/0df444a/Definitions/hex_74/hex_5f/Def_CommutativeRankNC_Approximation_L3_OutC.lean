-- Prove2me | Definitions.hex_74.hex_5f.Def_CommutativeRankNC_Approximation_L3_OutC
-- name    : CommutativeRankNC_Approximation_L3_OutC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:34:44.489201+00:00
-- url     : https://prove2.me/theorems/745f0f6c-8b77-5771-a419-64c27414e496
-- title:
--   Output encoding component (part 3): depth and size
-- statement:
--   Depth bound $O(L\log N)$ and polynomial size bounds of the output encoding component.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_b5.hex_bc.Def_CommutativeRankNC_Approximation_L3_OutB
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
structure HypD (P : Prog) (N slf : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H D : ℕ) : Prop where
  fW : ∀ σ, WE.eval N σ = W
  fL : ∀ σ, LE.eval N σ = L
  fH : ∀ σ, HE.eval N σ = H
  fW3 : 3 ≤ W
  fWL : W ≤ 2 ^ L
  fHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H
  fP : P.decls[slf]? = some ((outRoot WE LE HE nOne Y).compile slf)
  fnOne : ∀ ctx R σ (e : E), e.eval N σ ≤ N →
    ROk P N slf ctx R σ (nOne e) ∧ refD P N slf ctx R σ (nOne e) ≤ D
  fY : ∀ ctx R σ (eu ev ep eb : E), eu.eval N σ < N → ev.eval N σ < N → ep.eval N σ < 2 →
    eb.eval N σ < W → ROk P N slf ctx R σ (Y eu ev ep eb) ∧
    refD P N slf ctx R σ (Y eu ev ep eb) ≤ D
section
variable {P : Prog} {N self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H D : ℕ}
theorem HypD.env0 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [0]) 8 3 [0, u, v]
      (csBinDims LE WE) (csBinBody 3 LE WE (fun p b => Y (.v 1) (.v 2) p b)) :=
  leafEnv_of P N self _ h.fP [0] [u, v] [0, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csBin, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem HypD.env1 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [1]) 8 3 [1, u, v]
      (sufOrDims WE LE) (sufOrBody 3 WE LE
        (fun i => rBIN (.v 1) (.v 2) (.add (.mul (.c 2) LE) (.c 2)) (.c 4) i)) :=
  leafEnv_of P N self _ h.fP [1] [u, v] [1, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, sufOr, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem HypD.env2 (h : HypD P N self WE LE HE nOne Y W L H D) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [2]) 8 1 [2]
      (sufOrDims (.add .N (.c 1)) HE) (sufOrBody 1 (.add .N (.c 1)) HE nOne) :=
  leafEnv_of P N self _ h.fP [2] [] [2] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, sufOr, InRange, InRangeL]; simpa using hdq)
theorem HypD.env3 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 3 [3, u, v]
      (miscDims WE) (miscBody WE LE HE) :=
  leafEnv_of P N self _ h.fP [3] [u, v] [3, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem HypD.env4 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 3 [4, u, v]
      (csSumDims HE WE) (csSumBody 3 HE (startS WE HE nOne)) :=
  leafEnv_of P N self _ h.fP [4] [u, v] [4, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csSum, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem HypD.env5 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [5]) 8 3 [5, u, v]
      (csBinDims LE WE) (csBinBody 3 LE WE (fun p b => rST HE (.v 1) (.v 2) p b)) :=
  leafEnv_of P N self _ h.fP [5] [u, v] [5, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csBin, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem HypD.env6 (h : HypD P N self WE LE HE nOne Y W L H D) (u v j : ℕ) (hu : u < N)
    (hv : v < N) (hj : j < LoutN N W) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [6]) 8 4 [6, u, v, j]
      (redDims LE) (redBody 4 LE true (oneS WE LE HE)) :=
  leafEnv_of P N self _ h.fP [6] [u, v, j] [6, u, v, j] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, redTree, InRange, InRangeL, LoutE, OE, E.eval, h.fW]
    exact ⟨hu, hv, by simpa [LoutN, LoutE, OE, E.eval, h.fW] using hj, hdq⟩)
theorem HypD.env7 (h : HypD P N self WE LE HE nOne Y W L H D) (j : ℕ)
    (hj : j < LoutN N W) :
    LeafEnv P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [7]) 8 2 [7, j]
      (redDims HE) (redBody 2 HE false (ortS WE LE)) :=
  leafEnv_of P N self _ h.fP [7] [j] [7, j] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, redTree, InRange, InRangeL, LoutE, OE, E.eval, h.fW]
    exact ⟨by simpa [LoutN, LoutE, OE, E.eval, h.fW] using hj, hdq⟩)
theorem HypD.xD (h : HypD P N self WE LE HE nOne Y W L H D) (c' c : ℕ) (σ : List ℕ) (d : List E)
    (hw : walk (outRoot WE LE HE nOne Y) [c] d = .c c :: d) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (.loc 0 [c] d) =
      dep P N self (padN 8 (c :: d.map (E.eval N σ))) :=
  xref_refD P N self _ 8 σ _ c d (ctx0 WE LE HE nOne Y c') hw
theorem HypD.xOk (h : HypD P N self WE LE HE nOne Y W L H D) (c' c : ℕ) (σ : List ℕ) (d : List E)
    (hw : walk (outRoot WE LE HE nOne Y) [c] d = .c c :: d)
    (hin : List.Forall₂ (· < ·) (padN 8 (c :: d.map (E.eval N σ)))
      ((declAt P self).dimsN N))
    (l' : List ℕ) (hσ : σ = padN 8 (c' :: l')) (hlt : c < c') :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (.loc 0 [c] d) :=
  xref_ROk P N self _ 8 σ _ c d (ctx0 WE LE HE nOne Y c') hw hin
    (by rw [hσ]; exact lexLt_padN_head 8 c c' _ _ hlt)
theorem HypD.inr0 (h : HypD P N self WE LE HE nOne Y W L H D) (u v r g i : ℕ) (hu : u < N)
    (hv : v < N) (hr : r < 2 * L + 3) (hg : g < 5) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [0, u, v, r, g, i]) ((declAt P self).dimsN N) :=
  (h.env0 u v hu hv).inr [r, g, i] (by simp [csBinDims, E.eval, h.fL, h.fW]; omega)
theorem HypD.inr1 (h : HypD P N self WE LE HE nOne Y W L H D) (u v r i : ℕ) (hu : u < N)
    (hv : v < N) (hr : r < L + 1) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [1, u, v, r, i]) ((declAt P self).dimsN N) :=
  (h.env1 u v hu hv).inr [r, i] (by simp [sufOrDims, E.eval, h.fL, h.fW]; omega)
theorem HypD.inr2 (h : HypD P N self WE LE HE nOne Y W L H D) (r j : ℕ) (hr : r < H + 1)
    (hj : j < N + 1) :
    List.Forall₂ (· < ·) (padN 8 [2, r, j]) ((declAt P self).dimsN N) :=
  h.env2.inr [r, j] (by simp [sufOrDims, E.eval, h.fH]; omega)
theorem HypD.inr3 (h : HypD P N self WE LE HE nOne Y W L H D) (u v g i : ℕ) (hu : u < N)
    (hv : v < N) (hg : g < 6) (hi : i < 2 * W + 7) :
    List.Forall₂ (· < ·) (padN 8 [3, u, v, g, i]) ((declAt P self).dimsN N) :=
  (h.env3 u v hu hv).inr [g, i] (by simp [miscDims, OE, E.eval, h.fW]; omega)
theorem HypD.rBIN_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w r g i : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rBIN u w r g i) =
      dep P N self (padN 8 [0, u.eval N σ, w.eval N σ, r.eval N σ,
        g.eval N σ, i.eval N σ]) :=
  h.xD c' 0 σ [u, w, r, g, i] rfl
theorem HypD.rTH_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w i : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rTH LE u w i) =
      dep P N self (padN 8 [1, u.eval N σ, w.eval N σ, L, i.eval N σ]) := by
  rw [rTH, h.xD c' 1 σ [u, w, LE, i] rfl]; simp [h.fL]
theorem HypD.rNS_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ) (j : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rNS HE j) =
      dep P N self (padN 8 [2, H, j.eval N σ]) := by
  rw [rNS, h.xD c' 2 σ [HE, j] rfl]; simp [h.fH]
theorem HypD.rMS_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w g i : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rMS u w g i) =
      dep P N self (padN 8 [3, u.eval N σ, w.eval N σ, g.eval N σ,
        i.eval N σ]) :=
  h.xD c' 3 σ [u, w, g, i] rfl
theorem HypD.rST_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w p b : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rST HE u w p b) =
      dep P N self (padN 8 [4, u.eval N σ, w.eval N σ, H, 1, 0,
        8 + p.eval N σ, b.eval N σ]) := by
  rw [rST, h.xD c' 4 σ _ rfl]; simp [h.fH, E.eval]
theorem HypD.rSB_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w i : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rSB LE u w i) =
      dep P N self (padN 8 [5, u.eval N σ, w.eval N σ, L + 1, 3,
        i.eval N σ]) := by
  rw [rSB, h.xD c' 5 σ _ rfl]; simp [h.fL, E.eval]
theorem HypD.rONE_D (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (σ : List ℕ)
    (u w j : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rONE LE u w j) =
      dep P N self (padN 8 [6, u.eval N σ, w.eval N σ, j.eval N σ, L, 0]) := by
  rw [rONE, h.xD c' 6 σ _ rfl]; simp [h.fL, E.eval]
theorem HypD.inr4 (h : HypD P N self WE LE HE nOne Y W L H D) (u v l s k g b : ℕ)
    (hu : u < N) (hv : v < N) (hl : l < H + 1) (hs : s < 2) (hk : k < 2 ^ H)
    (hg : g < 10) (hb : b < W) :
    List.Forall₂ (· < ·) (padN 8 [4, u, v, l, s, k, g, b]) ((declAt P self).dimsN N) :=
  (h.env4 u v hu hv).inr [l, s, k, g, b] (by simp [csSumDims, E.eval, h.fH, h.fW]; omega)
theorem HypD.inr5 (h : HypD P N self WE LE HE nOne Y W L H D) (u v r g i : ℕ) (hu : u < N)
    (hv : v < N) (hr : r < 2 * L + 3) (hg : g < 5) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [5, u, v, r, g, i]) ((declAt P self).dimsN N) :=
  (h.env5 u v hu hv).inr [r, g, i] (by simp [csBinDims, E.eval, h.fL, h.fW]; omega)
theorem HypD.inr6 (h : HypD P N self WE LE HE nOne Y W L H D) (u v j l k : ℕ) (hu : u < N)
    (hv : v < N) (hj : j < LoutN N W) (hl : l < L + 1) (hk : k < 2 ^ L) :
    List.Forall₂ (· < ·) (padN 8 [6, u, v, j, l, k]) ((declAt P self).dimsN N) :=
  (h.env6 u v j hu hv hj).inr [l, k] (by simp [redDims, E.eval, h.fL]; omega)
theorem HypD.rBIN_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w r g i : E) (hlt : 0 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hr : r.eval N (padN 8 (c' :: l')) < 2 * L + 3)
    (hg : g.eval N (padN 8 (c' :: l')) < 5)
    (hi : i.eval N (padN 8 (c' :: l')) < W) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rBIN u w r g i) :=
  h.xOk c' 0 _ [u, w, r, g, i] rfl (h.inr0 _ _ _ _ _ hu hv hr hg hi) l' rfl hlt
theorem HypD.rTH_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w i : E) (hlt : 1 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hi : i.eval N (padN 8 (c' :: l')) < W) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rTH LE u w i) := by
  refine h.xOk c' 1 _ [u, w, LE, i] rfl ?_ l' rfl hlt
  have := h.inr1 _ _ L _ hu hv (by omega) hi
  simpa [h.fL] using this
theorem HypD.rNS_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (j : E) (hlt : 2 < c') (hj : j.eval N (padN 8 (c' :: l')) < N + 1) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rNS HE j) := by
  refine h.xOk c' 2 _ [HE, j] rfl ?_ l' rfl hlt
  have := h.inr2 H _ (by omega) hj
  simpa [h.fH] using this
theorem HypD.rMS_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w g i : E) (hlt : 3 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hg : g.eval N (padN 8 (c' :: l')) < 6)
    (hi : i.eval N (padN 8 (c' :: l')) < 2 * W + 7) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rMS u w g i) :=
  h.xOk c' 3 _ [u, w, g, i] rfl (h.inr3 _ _ _ _ hu hv hg hi) l' rfl hlt
theorem HypD.rST_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w p b : E) (hlt : 4 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hp : p.eval N (padN 8 (c' :: l')) < 2)
    (hb : b.eval N (padN 8 (c' :: l')) < W) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rST HE u w p b) := by
  refine h.xOk c' 4 _ _ rfl ?_ l' rfl hlt
  have := h.inr4 _ _ H 1 0 (8 + p.eval N (padN 8 (c' :: l'))) _ hu hv (by omega)
    (by omega) (by positivity) (by omega) hb
  simpa [h.fH, E.eval] using this
theorem HypD.rSB_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w i : E) (hlt : 5 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hi : i.eval N (padN 8 (c' :: l')) < W) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rSB LE u w i) := by
  refine h.xOk c' 5 _ _ rfl ?_ l' rfl hlt
  have := h.inr5 _ _ (L + 1) 3 _ hu hv (by omega) (by omega) hi
  simpa [h.fL, E.eval] using this
theorem HypD.rONE_Ok (h : HypD P N self WE LE HE nOne Y W L H D) (c' : ℕ) (l' : List ℕ)
    (u w j : E) (hlt : 6 < c')
    (hu : u.eval N (padN 8 (c' :: l')) < N)
    (hv : w.eval N (padN 8 (c' :: l')) < N)
    (hj : j.eval N (padN 8 (c' :: l')) < LoutN N W) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rONE LE u w j) := by
  refine h.xOk c' 6 _ _ rfl ?_ l' rfl hlt
  have := h.inr6 _ _ _ L 0 hu hv hj (by omega) (by positivity)
  simpa [h.fL, E.eval] using this
theorem HypD.mselfD (h : HypD P N self WE LE HE nOne Y W L H D) (u v g i : ℕ)
    (hu : u < N) (hv : v < N) (gg : ℕ) (ii : E) :
    refD P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 (padN 8 [3, u, v, g, i])
      (.loc 3 [] [.c gg, ii]) =
      dep P N self (padN 8 [3, u, v, gg, ii.eval N (padN 8 [3, u, v, g, i])]) :=
  (h.env3 u v hu hv).oe_refd [g, i] [.c gg, ii]
theorem HypD.mselfOk (h : HypD P N self WE LE HE nOne Y W L H D) (u v g i : ℕ)
    (hu : u < N) (hv : v < N) (gg : ℕ) (ii : E) (hgg : gg < g) (hg : g < 6)
    (hii : ii.eval N (padN 8 [3, u, v, g, i]) < 2 * W + 7) :
    ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 (padN 8 [3, u, v, g, i])
      (.loc 3 [] [.c gg, ii]) :=
  (h.env3 u v hu hv).oe_rok [g, i] [.c gg, ii]
    (by simp [miscDims, OE, E.eval, h.fW]; omega) rfl
    (by simp only [List.map, E.eval, lexLt]; exact Or.inl hgg)
theorem HypD.hdq3 (h : HypD P N self WE LE HE nOne Y W L H D) (g i : ℕ) (hg : g < 6)
    (hi : i < 2 * W + 7) :
    List.Forall₂ (· < ·) [g, i] ((miscDims WE).map (E.eval N [])) := by
  simp [miscDims, OE, E.eval, h.fW]; omega
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
section
variable {P : Prog} {N self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H D : ℕ}
theorem HypD.d0 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N) (hv : v < N) :
    (∀ i < W, dep P N self (padN 8 [0, u, v, L + 1, 3, i]) ≤ D + 2 * L + 6) ∧
    (∀ i < W, dep P N self (padN 8 [0, u, v, 2 * L + 2, 4, i]) ≤ D + 3 * L + 10) := by
  have hb := csBin_dep P N self _ 8 3 [0, u, v] LE WE _ L W h.fL h.fW h.fWL (h.env0 u v hu hv) D
    (fun g i p hg hi hp => h.fY (pathCtx 0 (outRoot WE LE HE nOne Y) [0]) 8
        (padN 8 ([0, u, v] ++ [0, g, i])) (.v 1) (.v 2) (.c p) (.v (3 + 2))
        (by simp [E.eval, padN, hu]) (by simp [E.eval, padN, hv]) (by simp [E.eval, hp])
        (by simp [E.eval, padN, hi]))
  exact ⟨fun i hi => hb.1 i hi, fun i hi => hb.2.2 i hi⟩
theorem HypD.d1 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N) (hv : v < N) :
    ∀ i < W, dep P N self (padN 8 [1, u, v, L, i]) ≤ D + 4 * L + 11 := by
  have hs := sufOr_dep_proof P N self _ 8 3 [1, u, v] WE LE _ W L h.fW h.fL (h.env1 u v hu hv)
    (D + 3 * L + 10) (fun i hi => by
      have hw : walk (outRoot WE LE HE nOne Y) [0]
          [.v 1, .v 2, .add (.mul (.c 2) LE) (.c 2), .c 4, .v (3 + 1)] =
          .c 0 :: [.v 1, .v 2, .add (.mul (.c 2) LE) (.c 2), .c 4, .v (3 + 1)] := rfl
      constructor
      · refine h.xOk 1 0 _ _ hw ?_ [u, v, 0, i] (by simp) (by norm_num)
        simpa [E.eval, padN, h.fL] using h.inr0 u v (2 * L + 2) 4 i hu hv (by omega) (by omega) hi
      · simp only [rBIN]
        rw [h.xD 1 0 _ _ hw]
        have := (h.d0 u v hu hv).2 i hi
        simpa [E.eval, padN, h.fL] using this)
  intro i hi
  exact le_trans (hs i hi) (by omega)
theorem HypD.d2 (h : HypD P N self WE LE HE nOne Y W L H D) :
    ∀ j < N + 1, dep P N self (padN 8 [2, H, j]) ≤ D + 1 + H := by
  have hs := sufOr_dep_proof P N self _ 8 1 [2] (.add .N (.c 1)) HE nOne (N + 1) H
    (by simp [E.eval]) h.fH h.env2 D (fun j hj => by
      have := h.fnOne (pathCtx 0 (outRoot WE LE HE nOne Y) [2]) 8 (padN 8 ([2] ++ [0, j]))
        (.v (1 + 1)) (by simp [E.eval, padN]; omega)
      exact this)
  intro j hj; exact hs j hj
theorem HypD.d30 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 0, i]) ≤ D + H + 2 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [0, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [0, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [0, i])).getD 3 0 = 0 := rfl
  show dep P N self (padN 8 ([3, u, v] ++ [0, i])) ≤ _
  refine le_trans (env.hdep [0, i] (h.hdq3 0 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    exact ⟨h.rNS_Ok 3 _ _ (by norm_num) (by show u + 1 < N + 1; omega),
      h.rNS_Ok 3 _ _ (by norm_num) (by show v + 1 < N + 1; omega)⟩
  · simp only [miscBody, bd, h.rNS_D, E.eval, g1, g2, g3, Nat.reduceLT, ↓reduceIte]
    have := h.d2 (u + 1) (by omega); have := h.d2 (v + 1) (by omega); omega
theorem HypD.d31 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 1, i]) ≤ D + 4 * L + 12 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [1, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [1, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [1, i])).getD 3 0 = 1 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [1, i])).getD 4 0 = i := rfl
  show dep P N self (padN 8 ([3, u, v] ++ [1, i])) ≤ _
  refine le_trans (env.hdep [1, i] (h.hdq3 1 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW]; exact h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv hiW
    · rw [if_neg hiW]; trivial
  · simp only [miscBody, bd, h.rTH_D, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW]; have := h.d1 u v hu hv i hiW; omega
    · rw [if_neg hiW]; omega
theorem HypD.d32 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 2, i]) ≤ D + 4 * L + 13 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [2, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [2, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [2, i])).getD 3 0 = 2 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [2, i])).getD 4 0 = i := rfl
  show dep P N self (padN 8 ([3, u, v] ++ [2, i])) ≤ _
  refine le_trans (env.hdep [2, i] (h.hdq3 2 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, cpy, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases i0 : i < 1
    · rw [if_pos i0]; trivial
    · rw [if_neg i0]
      by_cases i1 : i < 2
      · rw [if_pos i1]
        exact ⟨h.mselfOk u v 2 i hu hv 1 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
          h.mselfOk u v 2 i hu hv 1 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega)⟩
      · rw [if_neg i1]
        by_cases i2 : i - 2 < W
        · rw [if_pos i2]
          refine ⟨h.mselfOk u v 2 i hu hv 1 _ (by norm_num) (by norm_num) ?_,
            h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv ?_⟩
          · show i - 1 < 2 * W + 7; omega
          · show i - 2 < W; exact i2
        · rw [if_neg i2]; trivial
  · simp only [miscBody, bd, cpy, h.rTH_D, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [2, i]) = padN 8 [3, u, v, 2, i] from rfl]
    simp only [h.mselfD u v 2 i hu hv, E.eval, show (padN 8 [3, u, v, 2, i]).getD 4 0 = i from rfl]
    by_cases i0 : i < 1
    · rw [if_pos i0]; omega
    · rw [if_neg i0]
      by_cases i1 : i < 2
      · rw [if_pos i1]; have := h.d31 u v hu hv 0 (by omega); omega
      · rw [if_neg i1]
        by_cases i2 : i - 2 < W
        · rw [if_pos i2]
          have := h.d31 u v hu hv (i - 1) (by omega); have := h.d1 u v hu hv (i - 2) i2; omega
        · rw [if_neg i2]; omega
theorem HypD.d33 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 3, i]) ≤ D + 4 * L + 14 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [3, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [3, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [3, i])).getD 3 0 = 3 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [3, i])).getD 4 0 = i := rfl
  have hW3 := h.fW3
  show dep P N self (padN 8 ([3, u, v] ++ [3, i])) ≤ _
  refine le_trans (env.hdep [3, i] (h.hdq3 3 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, cpy, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases i0 : i < 1
    · rw [if_pos i0]
      have hok := h.rBIN_Ok 3 [u, v, 3, i] (.v 1) (.v 2) (.add LE (.c 1)) (.c 3) (.sub WE (.c 1))
        (by norm_num) hu hv (by simp [E.eval, h.fL]; omega) (by simp [E.eval]) (by simp [E.eval, h.fW]; omega)
      exact ⟨hok, hok⟩
    · rw [if_neg i0]
      have hq : (i - 1) / 2 < 2 * W + 7 := by omega
      have hme := h.mselfOk u v 3 i hu hv 2 (.div (.sub (.v 4) (.c 1)) (.c 2)) (by norm_num)
        (by norm_num) (by show (i - 1) / 2 < 2 * W + 7; exact hq)
      by_cases i2 : (i - 1) / 2 < W
      · rw [if_pos i2]
        by_cases i3 : i % 2 < 1
        · rw [if_pos i3]
          exact ⟨h.rBIN_Ok 3 [u, v, 3, i] _ _ _ _ _ (by norm_num) hu hv
            (by simp [E.eval, h.fL]) (by simp [E.eval]) i2, hme⟩
        · rw [if_neg i3]
          exact ⟨h.rTH_Ok 3 [u, v, 3, i] _ _ _ (by norm_num) hu hv i2, hme⟩
      · rw [if_neg i2]; exact ⟨hme, hme⟩
  · simp only [miscBody, bd, cpy, h.rTH_D, h.rBIN_D, E.eval, g1, g2, g3, g4, h.fW, h.fL,
      Nat.reduceLT, ↓reduceIte, max_self]
    rw [show padN 8 ([3, u, v] ++ [3, i]) = padN 8 [3, u, v, 3, i] from rfl]
    simp only [h.mselfD u v 3 i hu hv, E.eval, show (padN 8 [3, u, v, 3, i]).getD 4 0 = i from rfl]
    by_cases i0 : i < 1
    · rw [if_pos i0]; have := (h.d0 u v hu hv).1 (W - 1) (by omega); omega
    · rw [if_neg i0]
      have hq : (i - 1) / 2 < 2 * W + 7 := by omega
      have h2 := h.d32 u v hu hv _ hq
      by_cases i2 : (i - 1) / 2 < W
      · rw [if_pos i2]
        by_cases i3 : i % 2 < 1
        · rw [if_pos i3]; have := (h.d0 u v hu hv).2 _ i2; omega
        · rw [if_neg i3]; have := h.d1 u v hu hv _ i2; omega
      · rw [if_neg i2]; omega
theorem HypD.d34 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 4, i]) ≤ D + 4 * L + H + 15 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g3 : (padN 8 ([3, u, v] ++ [4, i])).getD 3 0 = 4 := rfl
  show dep P N self (padN 8 ([3, u, v] ++ [4, i])) ≤ _
  refine le_trans (env.hdep [4, i] (h.hdq3 4 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    exact ⟨h.mselfOk u v 4 i hu hv 0 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
      h.mselfOk u v 4 i hu hv 3 (.v 4) (by norm_num) (by norm_num) hi⟩
  · simp only [miscBody, bd, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [4, i]) = padN 8 [3, u, v, 4, i] from rfl]
    simp only [h.mselfD u v 4 i hu hv, E.eval, show (padN 8 [3, u, v, 4, i]).getD 4 0 = i from rfl]
    have := h.d30 u v hu hv 0 (by omega); have := h.d33 u v hu hv i hi; omega
theorem HypD.d35 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) : ∀ i < 2 * W + 7, dep P N self (padN 8 [3, u, v, 5, i]) ≤ D + 4 * L + H + 12 := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [5, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [5, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [5, i])).getD 3 0 = 5 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [5, i])).getD 4 0 = i := rfl
  show dep P N self (padN 8 ([3, u, v] ++ [5, i])) ≤ _
  refine le_trans (env.hdep [5, i] (h.hdq3 5 i (by norm_num) hi) ?ok) ?_
  · simp only [miscBody, BOk, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW]
      exact ⟨h.mselfOk u v 5 i hu hv 0 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
        h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv hiW⟩
    · rw [if_neg hiW]; trivial
  · simp only [miscBody, bd, h.rTH_D, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [5, i]) = padN 8 [3, u, v, 5, i] from rfl]
    simp only [h.mselfD u v 5 i hu hv, E.eval]
    by_cases hiW : i < W
    · rw [if_pos hiW]
      have := h.d30 u v hu hv 0 (by omega); have := h.d1 u v hu hv i hiW; omega
    · rw [if_neg hiW]; omega
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
section
variable {P : Prog} {N self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H D : ℕ}
theorem HypD.stD (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N)
    (hv : v < N) (s k p b : ℕ) (hs : s < 2) (hk : k < 2 ^ H) (hp : p < 2) (hb : b < W) :
    BOk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k p b)
      (startS WE HE nOne (.v (3 + 2)) (.c p) (.v (3 + 4))) ∧
    bd P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k p b)
      (startS WE HE nOne (.v (3 + 2)) (.c p) (.v (3 + 4))) ≤ D + 4 * L + H + 13 := by
  have g1 : (lv0 8 [4, u, v] s k p b).getD 1 0 = u := rfl
  have g2 : (lv0 8 [4, u, v] s k p b).getD 2 0 = v := rfl
  have g5 : (lv0 8 [4, u, v] s k p b).getD (3 + 2) 0 = k := rfl
  have g7 : (lv0 8 [4, u, v] s k p b).getD (3 + 4) 0 = b := rfl
  have hHN := h.fHN
  have hW3 := h.fW3
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  swap
  · simp only [startS, bd, BOk, E.eval, Nat.reduceLT, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  simp only [startS, bd, BOk, E.eval, g1, g2, g5, g7, h.fW, h.fH, Nat.reduceLT, ↓reduceIte]
  by_cases ha : k < N * N * (W + 1)
  · simp only [if_pos ha]
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0] at ha; simp at ha
      · exact h0
    have he : k / (W + 1) < N * N := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact ha
    have hu' : k / (W + 1) / N < N := by rw [Nat.div_lt_iff_lt_mul hN0]; exact he
    have hv' : k / (W + 1) % N < N := Nat.mod_lt _ hN0
    by_cases hb' : k % (W + 1) < W
    · simp only [if_pos hb']
      by_cases b1 : b < 1
      · simp only [if_pos b1]; exact ⟨trivial, by simp [bd]⟩
      · simp only [if_neg b1]
        by_cases b2 : b < 2
        · simp only [if_pos b2]
          by_cases hl : k / (W + 1) < u * N + v
          · simp only [if_pos hl]
            have hok := h.rMS_Ok 4 [u, v, 0, s, k, 8 + 0, b] (.div (.div (.v (3 + 2)) (.add WE (.c 1))) .N)
              (.mod (.div (.v (3 + 2)) (.add WE (.c 1))) .N) (.c 5) (.mod (.v (3 + 2)) (.add WE (.c 1)))
              (by norm_num) (by simp only [E.eval, h.fW]; exact hu')
              (by simp only [E.eval, h.fW]; exact hv') (by simp [E.eval])
              (by simp only [E.eval, h.fW]; show k % (W + 1) < 2 * W + 7; omega)
            refine ⟨⟨hok, hok⟩, ?_⟩
            simp only [cpy, bd, h.rMS_D, E.eval, h.fW, max_self]
            rw [show (lv0 8 [4, u, v] s k 0 b).getD (3 + 2) 0 = k from rfl]
            have := h.d35 _ _ hu' hv' (k % (W + 1)) (by omega); omega
          · simp only [if_neg hl]; exact ⟨trivial, by simp [bd]⟩
        · simp only [if_neg b2]; exact ⟨trivial, by simp [bd]⟩
    · simp only [if_neg hb']
      by_cases b3 : b < 3
      · simp only [if_pos b3]
        by_cases hl : k / (W + 1) < u * N + v
        · simp only [if_pos hl]
          have hok := h.rMS_Ok 4 [u, v, 0, s, k, 8 + 0, b] (.div (.div (.v (3 + 2)) (.add WE (.c 1))) .N)
            (.mod (.div (.v (3 + 2)) (.add WE (.c 1))) .N) (.c 0) (.c 0)
            (by norm_num) (by simp only [E.eval, h.fW]; exact hu')
            (by simp only [E.eval, h.fW]; exact hv') (by simp [E.eval]) (by simp [E.eval])
          refine ⟨⟨hok, hok⟩, ?_⟩
          simp only [cpy, bd, h.rMS_D, E.eval, h.fW, max_self]
          rw [show (lv0 8 [4, u, v] s k 0 b).getD (3 + 2) 0 = k from rfl]
          have := h.d30 _ _ hu' hv' 0 (by omega); omega
        · simp only [if_neg hl]; exact ⟨trivial, by simp [bd]⟩
      · simp only [if_neg b3]; exact ⟨trivial, by simp [bd]⟩
  · simp only [if_neg ha]
    by_cases hc : k - N * N * (W + 1) < N + 1
    · simp only [if_pos hc]
      have hn1 := h.fnOne (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k 0 b)
        (.sub (.v (3 + 2)) (.mul (.mul .N .N) (.add WE (.c 1))))
        (by simp only [E.eval, g5, h.fW]; omega)
      rw [pw2c_eval]
      simp only [E.eval, g7, h.fH]
      split_ifs <;> first
        | exact ⟨⟨hn1.1, hn1.1⟩, by simp only [bd, cpy, max_self]; omega⟩
        | exact ⟨trivial, by simp [bd]⟩
    · simp only [if_neg hc]; exact ⟨trivial, by simp [bd]⟩
theorem HypD.d4 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N) (hv : v < N) :
    ∀ p < 2, ∀ b < W, dep P N self (padN 8 [4, u, v, H, 1, 0, 8 + p, b]) ≤
      D + 4 * L + 13 * H + 13 := by
  have hc := csSum_dep P N self _ 8 3 [4, u, v] HE WE (startS WE HE nOne) H W h.fH h.fW
    (h.env4 u v hu hv) (D + 4 * L + H + 13)
    (fun s k p b hs hk hp hb => h.stD u v hu hv s k p b hs hk hp hb)
  intro p hp b hb
  exact le_trans (hc p hp b hb) (by omega)
theorem HypD.d5 (h : HypD P N self WE LE HE nOne Y W L H D) (u v : ℕ) (hu : u < N) (hv : v < N) :
    ∀ i < W, dep P N self (padN 8 [5, u, v, L + 1, 3, i]) ≤ D + 6 * L + 13 * H + 19 := by
  have hb := csBin_dep P N self _ 8 3 [5, u, v] LE WE _ L W h.fL h.fW h.fWL (h.env5 u v hu hv)
    (D + 4 * L + 13 * H + 13)
    (fun g i p hg hi hp => by
      refine ⟨h.rST_Ok 5 [u, v, 0, g, i] _ _ _ _ (by norm_num) hu hv hp hi, ?_⟩
      rw [h.rST_D 5 _ _ _ _ _]
      exact h.d4 u v hu hv p hp i hi)
  intro i hi
  exact le_trans (hb.1 i hi) (by omega)
theorem HypD.d6 (h : HypD P N self WE LE HE nOne Y W L H D) (u v j : ℕ) (hu : u < N)
    (hv : v < N) (hj : j < LoutN N W) :
    dep P N self (padN 8 [6, u, v, j, L, 0]) ≤ D + 7 * L + 13 * H + 20 := by
  have env := h.env6 u v j hu hv hj
  have hr := redTree_dep_proof P N self _ 8 4 [6, u, v, j] LE true (oneS WE LE HE) L h.fL env
    (D + 6 * L + 13 * H + 20)
    (fun k hk => by
      have g1 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 1 0 = u := rfl
      have g2 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 2 0 = v := rfl
      have g3 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 3 0 = j := rfl
      have g5 : (padN 8 ([6, u, v, j] ++ [0, k])).getD (4 + 1) 0 = k := rfl
      simp only [oneS, bd, BOk, E.eval, g3, g5, h.fW, h.fH, pw2c_eval, cpy, h.rSB_D, g1, g2]
      by_cases hkW : k < W
      · have hok : ROk P N self (pathCtx 0 (outRoot WE LE HE nOne Y) [6]) 8
            (padN 8 ([6, u, v, j] ++ [0, k])) (rSB LE (.v 1) (.v 2) (.v (4 + 1))) :=
          h.rSB_Ok 6 [u, v, j, 0, k] _ _ _ (by norm_num) hu hv hkW
        simp only [if_pos hkW]
        have := h.d5 u v hu hv k hkW
        split_ifs <;> first
          | exact ⟨⟨hok, hok⟩, by simp only [max_self]; omega⟩
          | exact ⟨hok, by omega⟩
      · simp only [if_neg hkW]
        exact ⟨trivial, by omega⟩)
  simp only [List.cons_append, List.nil_append] at hr
  exact le_trans hr (by omega)
theorem HypD.d7 (h : HypD P N self WE LE HE nOne Y W L H D) (j : ℕ) (hj : j < LoutN N W) :
    dep P N self (padN 8 [7, j, H, 0]) ≤ D + 7 * L + 14 * H + 21 := by
  have env := h.env7 j hj
  have hr := redTree_dep_proof P N self _ 8 2 [7, j] HE false (ortS WE LE) H h.fH env
    (D + 7 * L + 13 * H + 21)
    (fun k hk => by
      have g1 : (padN 8 ([7, j] ++ [0, k])).getD 1 0 = j := rfl
      have g3 : (padN 8 ([7, j] ++ [0, k])).getD (2 + 1) 0 = k := rfl
      have g1' : (padN 8 (7 :: [j, 0, k])).getD 1 0 = j := rfl
      have g3' : (padN 8 (7 :: [j, 0, k])).getD (2 + 1) 0 = k := rfl
      simp only [ortS, OE, bd, BOk, E.eval, g1, g3, h.fW, h.rONE_D, h.rMS_D]
      by_cases hk1 : k < N * N * (2 * W + 7)
      · have hN0 : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0] at hk1; simp at hk1
          · exact h0
        have he : k / (2 * W + 7) < N * N := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hk1
        have hu' : k / (2 * W + 7) / N < N := by
          rw [Nat.div_lt_iff_lt_mul hN0]; exact he
        have hv' : k / (2 * W + 7) % N < N := Nat.mod_lt _ hN0
        have ho : k % (2 * W + 7) < 2 * W + 7 := Nat.mod_lt _ (by omega)
        simp only [if_pos hk1]
        by_cases hjo : j < k % (2 * W + 7)
        · simp only [if_pos hjo]; exact ⟨trivial, by simp [bd]⟩
        · simp only [if_neg hjo]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact h.rONE_Ok 7 [j, 0, k] _ _ _ (by norm_num)
              (by simp only [E.eval, h.fW, g3']; exact hu')
              (by simp only [E.eval, h.fW, g3']; exact hv')
              (by simp only [E.eval, h.fW, g3', g1']; omega)
          · exact h.rMS_Ok 7 [j, 0, k] _ _ _ _ (by norm_num)
              (by simp only [E.eval, h.fW, g3']; exact hu')
              (by simp only [E.eval, h.fW, g3']; exact hv')
              (by simp [E.eval])
              (by simp only [E.eval, h.fW, g3']; exact ho)
          · have := h.d6 _ _ _ hu' hv' (show j - k % (2 * W + 7) < LoutN N W by omega)
            have := h.d34 _ _ hu' hv' _ ho
            omega
      · simp only [if_neg hk1]; exact ⟨trivial, by simp [bd]⟩)
  simp only [List.cons_append, List.nil_append] at hr
  exact le_trans hr (by omega)
theorem HypD.outEnv (h : HypD P N self WE LE HE nOne Y W L H D)
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) :
    LeafEnv P N (self + 1) (pathCtx 0 (Block.leaf [LoutE WE] (outBody self HE)) []) 1 0 []
      [LoutE WE] (outBody self HE) :=
  leafEnv_of P N (self + 1) _ hP1 [] [] [] _ _ rfl rfl rfl (fun dq hdq => by
    simpa [InRange] using hdq)
theorem HypD.self_lt (h : HypD P N self WE LE HE nOne Y W L H D) : self < P.decls.length :=
  (List.getElem?_eq_some_iff.mp h.fP).1
theorem HypD.dOut (h : HypD P N self WE LE HE nOne Y W L H D)
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) (j : ℕ) (hj : j < LoutN N W) :
    dep P N (self + 1) [j] ≤ D + 7 * L + 14 * H + 22 := by
  have env := h.outEnv hP1
  have hdq : List.Forall₂ (· < ·) [j] ([LoutE WE].map (E.eval N [])) := by
    simp only [LoutE, OE, E.eval, h.fW, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
    unfold LoutN at hj; exact hj
  have m7 : (padE outR [.c 7, .v 0, HE, .c 0]).map (E.eval N (padN 1 ([] ++ [j]))) =
      padN 8 [7, j, H, 0] := by
    simp [padE, padN, outR, E.eval, h.fH]
  have m2 : (padE outR [.c 2, HE, .add (.v 0) (.c 1)]).map (E.eval N (padN 1 ([] ++ [j]))) =
      padN 8 [2, H, j + 1] := by
    simp [padE, padN, outR, E.eval, h.fH]
  have ok7 : ROk P N (self + 1) (pathCtx 0 (Block.leaf [LoutE WE] (outBody self HE)) []) 1
      (padN 1 ([] ++ [j])) (.ext self (padE outR [.c 7, .v 0, HE, .c 0])) := by
    refine ⟨by omega, h.self_lt, ?_⟩
    rw [m7]
    exact (h.env7 j hj).inr [H, 0] (by simp [redDims, E.eval, h.fH])
  have hg0 : (padN 1 ([] ++ [j])).getD 0 0 = j := rfl
  have d7 := h.d7 j hj
  show dep P N (self + 1) (padN 1 ([] ++ [j])) ≤ _
  refine le_trans (env.hdep [j] hdq ?ok) ?_
  · simp only [outBody, BOk, cpy, E.eval, hg0]
    by_cases hjN : j < N
    · rw [if_pos hjN]
      refine ⟨⟨by omega, h.self_lt, ?_⟩, ok7⟩
      rw [m2]
      exact h.inr2 H (j + 1) (by omega) (by omega)
    · rw [if_neg hjN]; exact ⟨ok7, ok7⟩
  · simp only [outBody, bd, cpy, refD, E.eval, hg0, m7, m2]
    by_cases hjN : j < N
    · rw [if_pos hjN]; have := h.d2 (j + 1) (by omega); omega
    · rw [if_neg hjN]; omega
end
theorem out_dep_proof (P : Prog) (N self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H : ℕ)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hH : ∀ σ, HE.eval N σ = H)
    (hW3 : 3 ≤ W) (hWL : W ≤ 2 ^ L) (hHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H)
    (hP : P.decls[self]? = some ((outRoot WE LE HE nOne Y).compile self))
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) (D : ℕ)
    (hnOne : ∀ ctx R σ (e : E), e.eval N σ ≤ N →
      ROk P N self ctx R σ (nOne e) ∧ refD P N self ctx R σ (nOne e) ≤ D)
    (hY : ∀ ctx R σ (eu ev ep eb : E), eu.eval N σ < N → ev.eval N σ < N → ep.eval N σ < 2 →
      eb.eval N σ < W → ROk P N self ctx R σ (Y eu ev ep eb) ∧
      refD P N self ctx R σ (Y eu ev ep eb) ≤ D) :
    ∀ j < LoutN N W, dep P N (self + 1) [j] ≤ D + 7 * L + 14 * H + 30 := by
  have h : HypD P N self WE LE HE nOne Y W L H D := ⟨hW, hL, hH, hW3, hWL, hHN, hP, hnOne, hY⟩
  intro j hj
  exact le_trans (h.dOut hP1 j hj) (by omega)
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Out
open Blk CS
theorem out_dep (P : Prog) (N self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H : ℕ)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hH : ∀ σ, HE.eval N σ = H)
    (hW3 : 3 ≤ W) (hWL : W ≤ 2 ^ L) (hHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H)
    (hP : P.decls[self]? = some ((outRoot WE LE HE nOne Y).compile self))
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) (D : ℕ)
    (hnOne : ∀ ctx R σ (e : E), e.eval N σ ≤ N →
      ROk P N self ctx R σ (nOne e) ∧ refD P N self ctx R σ (nOne e) ≤ D)
    (hY : ∀ ctx R σ (eu ev ep eb : E), eu.eval N σ < N → ev.eval N σ < N → ep.eval N σ < 2 →
      eb.eval N σ < W → ROk P N self ctx R σ (Y eu ev ep eb) ∧
      refD P N self ctx R σ (Y eu ev ep eb) ≤ D) :
    ∀ j < LoutN N W, dep P N (self + 1) [j] ≤ D + 7 * L + 14 * H + 30  :=
  @CommutativeRankNC.Approximation.UC.Out.out_dep_proof P N self WE LE HE nOne Y W L H hW hL hH hW3 hWL hHN hP hP1 D hnOne hY
end CommutativeRankNC.Approximation.UC.Out
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem pow_ite_min (a b : ℕ) : 2 ^ (if a < b then a else b) = min (2 ^ a) (2 ^ b) := by
  split_ifs with h
  · rw [min_eq_left (Nat.pow_le_pow_right (by norm_num) h.le)]
  · rw [min_eq_right (Nat.pow_le_pow_right (by norm_num) (by omega))]
theorem pow_min' (a b : ℕ) : 2 ^ min a b = min (2 ^ a) (2 ^ b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]
theorem getD_lt_of (σ : List ℕ) (B : ℕ) (hσ : ∀ i ∈ σ, i < B) (hB : 0 < B) (i : ℕ) :
    σ.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : σ[i]? with
  | none => simpa using hB
  | some a => simpa using hσ a (List.mem_of_getElem? h)
theorem sufOr_exprs_maxv (N B : ℕ) (σ : List ℕ) (t : ℕ) (ME KE : E) (X : E → BRef) (K : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hK : KE.eval N σ = K) (hKm : KE.maxv N σ < B)
    (h2 : 2 ^ K < B) (hMm : ME.maxv N σ < B)
    (hX : ∀ e ∈ BRef.exprs (X (.v (t + 1))), e.maxv N σ < 2 * (B * B) + 2) :
    ∀ e ∈ BBody.exprs (sufOrBody t ME KE X), e.maxv N σ < 2 * (B * B) + 2 := by
  have g0 := getD_lt_of σ B hσ (by omega) t
  have g1 := getD_lt_of σ B hσ (by omega) (t + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hX' := hX
  simp only [BRef.exprs] at hX'
  simp only [sufOrBody, BBody.exprs, BRef.exprs, cpy, pw2c, List.forall_mem_cons,
    List.forall_mem_append, E.maxv, E.eval, hK, pow_ite_min, max_lt_iff]
  split_ands <;> first | exact hX' | (intro x hx; simp at hx) | omega
theorem redBody_exprs_maxv (N B : ℕ) (σ : List ℕ) (t : ℕ) (hE : E) (isAnd : Bool) (S : E → BBody)
    (h : ℕ) (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hh : hE.eval N σ = h) (hhm : hE.maxv N σ < B)
    (h2 : 2 ^ h < B)
    (hS : ∀ e ∈ BBody.exprs (S (.v (t + 1))), e.maxv N σ < 2 * (B * B) + 2) :
    ∀ e ∈ BBody.exprs (redBody t hE isAnd S), e.maxv N σ < 2 * (B * B) + 2 := by
  have g0 := getD_lt_of σ B hσ (by omega) t
  have g1 := getD_lt_of σ B hσ (by omega) (t + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  cases isAnd <;>
  simp only [redBody, BBody.exprs, BRef.exprs, pw2c, Bool.false_eq_true, if_false, if_true,
    List.forall_mem_cons, List.forall_mem_append, E.maxv, E.eval, hh, pow_ite_min, max_lt_iff] <;>
  split_ands <;> first | exact hS | (intro x hx; simp at hx) | omega
section
variable (N B : ℕ) (WE LE HE : E) (W L H : ℕ)
  (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hH : ∀ σ, HE.eval N σ = H)
  (hHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H)
  (hB : 10 < B) (h2H : 2 ^ H < B) (h2L : 2 * 2 ^ L + 3 < B) (hWB : 2 * W + 8 < B)
  (hWm : ∀ σ, WE.maxv N σ < B) (hLm : ∀ σ, LE.maxv N σ < B) (hHm : ∀ σ, HE.maxv N σ < B)
include hW hL hH hHN hB h2H h2L hWB hWm hLm hHm
theorem misc_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ e ∈ BBody.exprs (miscBody WE LE HE), e.maxv N σ < 2 * (B * B) + 2 := by
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g2 := getD_lt_of σ B hσ (by omega) 2
  have g3 := getD_lt_of σ B hσ (by omega) 3
  have g4 := getD_lt_of σ B hσ (by omega) 4
  have g4' := getD_lt_of σ B hσ (by omega) (3 + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hLL := Nat.lt_two_pow_self (n := L)
  have := hWm σ; have := hLm σ; have := hHm σ
  simp only [miscBody, BBody.exprs, BRef.exprs, cpy, rNS, rTH, rBIN, List.forall_mem_cons,
    List.forall_mem_append, E.maxv, E.eval, hW, hL, hH, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
theorem startS_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) (nOne : E → BRef)
    (hnx : ∀ σ (e : E) (M : ℕ), e.maxv N σ < M → ∀ f ∈ BRef.exprs (nOne e), f.maxv N σ < M)
    (p : ℕ) (hp : p < 2) :
    ∀ e ∈ BBody.exprs (startS WE HE nOne (.v (3 + 2)) (.c p) (.v (3 + 4))),
      e.maxv N σ < 2 * (B * B) + 2 := by
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g2 := getD_lt_of σ B hσ (by omega) 2
  have g5 := getD_lt_of σ B hσ (by omega) 5
  have g7 := getD_lt_of σ B hσ (by omega) 7
  have g5' := getD_lt_of σ B hσ (by omega) (3 + 2)
  have g7' := getD_lt_of σ B hσ (by omega) (3 + 4)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have := hWm σ; have := hHm σ
  have hN1 : N * N * (W + 1) ≤ N * N * (2 * W + 7) := Nat.mul_le_mul_left _ (by omega)
  have hN2 : N * N ≤ N * N * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hN3 : N ≤ N * N * (2 * W + 7) + N := by omega
  have m1 : σ.getD 1 0 * N ≤ B * B := Nat.mul_le_mul g1.le (by omega)
  have hn' := hnx σ (.sub (.v (3 + 2)) (.mul (.mul .N .N) (.add WE (.c 1)))) (2 * (B * B) + 2)
    (by simp only [E.maxv, E.eval, hW, max_lt_iff]; omega)
  simp only [BRef.exprs] at hn'
  simp only [startS, BBody.exprs, BRef.exprs, cpy, rMS, pw2c, List.forall_mem_cons,
    List.forall_mem_append, E.maxv, E.eval, hW, hH, pow_ite_min, max_lt_iff]
  split_ands <;> first | exact hn' | (intro x hx; simp at hx) | omega
theorem oneS_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ e ∈ BBody.exprs (oneS WE LE HE (.v (4 + 1))), e.maxv N σ < 2 * (B * B) + 2 := by
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g2 := getD_lt_of σ B hσ (by omega) 2
  have g3 := getD_lt_of σ B hσ (by omega) 3
  have g5 := getD_lt_of σ B hσ (by omega) 5
  have g5' := getD_lt_of σ B hσ (by omega) (4 + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hLL := Nat.lt_two_pow_self (n := L)
  have := hWm σ; have := hHm σ; have := hLm σ
  simp only [oneS, BBody.exprs, BRef.exprs, cpy, rSB, pw2c, List.forall_mem_cons,
    List.forall_mem_append, E.maxv, E.eval, hL, hH, pow_ite_min, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
theorem ortS_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ e ∈ BBody.exprs (ortS WE LE (.v (2 + 1))), e.maxv N σ < 2 * (B * B) + 2 := by
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g3 := getD_lt_of σ B hσ (by omega) 3
  have g3' := getD_lt_of σ B hσ (by omega) (2 + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hLL := Nat.lt_two_pow_self (n := L)
  have := hWm σ; have := hLm σ
  have hN2 : N * N ≤ N * N * (2 * W + 7) := Nat.le_mul_of_pos_right _ (by omega)
  have hN3 : N ≤ N * N * (2 * W + 7) + N := by omega
  simp only [ortS, OE, BBody.exprs, BRef.exprs, rONE, rMS, List.forall_mem_cons,
    List.forall_mem_append, E.maxv, E.eval, hW, hL, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
theorem outBody_exprs_maxv (self : ℕ) (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ e ∈ BBody.exprs (outBody self HE), e.maxv N σ < 2 * (B * B) + 2 := by
  have g0 := getD_lt_of σ B hσ (by omega) 0
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have := hHm σ
  have hN3 : N ≤ N * N * (2 * W + 7) + N := by omega
  simp only [outBody, padE, outR, BBody.exprs, BRef.exprs, cpy, List.length_cons, List.length_nil,
    List.replicate, List.forall_mem_cons, List.cons_append, List.nil_append,
    List.forall_mem_append, E.maxv, E.eval, hH, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
theorem rST_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ p < 2, ∀ e ∈ BRef.exprs (rST HE (.v 1) (.v 2) (.c p) (.v (3 + 2))),
      e.maxv N σ < 2 * (B * B) + 2 := by
  intro p hp
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g2 := getD_lt_of σ B hσ (by omega) 2
  have g5 := getD_lt_of σ B hσ (by omega) 5
  have g5' := getD_lt_of σ B hσ (by omega) (3 + 2)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have := hHm σ
  simp only [rST, BRef.exprs, List.forall_mem_cons, E.maxv, E.eval, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
theorem rBIN1_exprs_maxv (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) :
    ∀ e ∈ BRef.exprs (rBIN (.v 1) (.v 2) (.add (.mul (.c 2) LE) (.c 2)) (.c 4) (.v (3 + 1))),
      e.maxv N σ < 2 * (B * B) + 2 := by
  have g1 := getD_lt_of σ B hσ (by omega) 1
  have g2 := getD_lt_of σ B hσ (by omega) 2
  have g4 := getD_lt_of σ B hσ (by omega) 4
  have g4' := getD_lt_of σ B hσ (by omega) (3 + 1)
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hLL := Nat.lt_two_pow_self (n := L)
  have := hLm σ
  simp only [rBIN, BRef.exprs, List.forall_mem_cons, E.maxv, E.eval, hL, max_lt_iff]
  split_ands <;> first | (intro x hx; simp at hx) | omega
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem oe_cmax_loc (a : ℕ) (p : List ℕ) (d : List E) :
    BRef.cmax (.loc a p d) = p.foldr max 0 := rfl
theorem oe_cmax_csSum (t : ℕ) (hE WE : E) (S : E → E → E → BBody) (C : ℕ)
    (h : ∀ p, BBody.cmax (S (.v (t + 2)) (.c p) (.v (t + 4))) ≤ C) :
    cmax (csSum t hE WE S) ≤ C := by
  have h0 := h 0; have h1 := h 1
  simp [csSum, cmax, csSumBody, faBody, BBody.cmax, cpy, oe_cmax_loc]
  omega
theorem oe_cmax_csBin (t : ℕ) (LE WE : E) (X : E → E → BRef) (C : ℕ)
    (h : ∀ p i, BRef.cmax (X p i) ≤ C) :
    cmax (csBin t LE WE X) ≤ C := by
  simp [csBin, cmax, csBinBody, BBody.cmax, cpy, h, oe_cmax_loc]
theorem outRoot_cmax (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef)
    (hnc : ∀ e, BRef.cmax (nOne e) ≤ 8) (hYc : ∀ eu ev ep eb, BRef.cmax (Y eu ev ep eb) ≤ 8) :
    cmax (outRoot WE LE HE nOne Y) ≤ 8 := by
  have c0 := oe_cmax_csBin 3 LE WE (fun p b => Y (.v 1) (.v 2) p b) 8 (fun p i => hYc _ _ _ _)
  have c5 := oe_cmax_csBin 3 LE WE (fun p b => rST HE (.v 1) (.v 2) p b) 8
    (fun p i => by simp [rST, oe_cmax_loc])
  have c4 := oe_cmax_csSum 3 HE WE (startS WE HE nOne) 8 (fun p => by
    simp only [startS, BBody.cmax, cpy, rMS, oe_cmax_loc, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [hnc])
  have c1 : cmax (sufOr 3 WE LE
      (fun i => rBIN (.v 1) (.v 2) (.add (.mul (.c 2) LE) (.c 2)) (.c 4) i)) ≤ 8 := by
    simp [sufOr, cmax, sufOrBody, BBody.cmax, cpy, rBIN, oe_cmax_loc]
  have c2 : cmax (sufOr 1 (.add .N (.c 1)) HE nOne) ≤ 8 := by
    simp [sufOr, cmax, sufOrBody, BBody.cmax, cpy, oe_cmax_loc, hnc]
  have c3 : cmax (Block.leaf (miscDims WE) (miscBody WE LE HE)) ≤ 8 := by
    simp [cmax, miscBody, BBody.cmax, cpy, rNS, rTH, rBIN, oe_cmax_loc]
  have c6 : cmax (redTree 4 LE true (oneS WE LE HE)) ≤ 8 := by
    simp [redTree, cmax, redBody, oneS, BBody.cmax, cpy, rSB, oe_cmax_loc]
  have c7 : cmax (redTree 2 HE false (ortS WE LE)) ≤ 8 := by
    simp [redTree, cmax, redBody, ortS, BBody.cmax, cpy, rONE, rMS, oe_cmax_loc]
  simp only [outRoot, cmax, cmaxL, List.length_cons, List.length_nil, max_le_iff]
  exact ⟨by norm_num, c0, c1, c2, c3, c4, c5, c6, c7, Nat.zero_le _⟩
theorem out_bounded_proof (N B self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H : ℕ)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hH : ∀ σ, HE.eval N σ = H)
    (hHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H)
    (hB : 10 < B) (h2H : 2 ^ H < B) (h2L : 2 * 2 ^ L + 3 < B) (hWB : 2 * W + 8 < B)
    (hWm : ∀ σ, WE.maxv N σ < B) (hLm : ∀ σ, LE.maxv N σ < B) (hHm : ∀ σ, HE.maxv N σ < B)
    (hnx : ∀ σ (e : E) (M : ℕ), e.maxv N σ < M → ∀ f ∈ BRef.exprs (nOne e), f.maxv N σ < M)
    (hYx : ∀ σ (eu ev ep eb : E) (M : ℕ), eu.maxv N σ < M → ev.maxv N σ < M →
      ep.maxv N σ < M → eb.maxv N σ < M → ∀ f ∈ BRef.exprs (Y eu ev ep eb), f.maxv N σ < M)
    (hnc : ∀ e, BRef.cmax (nOne e) ≤ 8) (hYc : ∀ eu ev ep eb, BRef.cmax (Y eu ev ep eb) ≤ 8) :
    (∀ e ∈ ((outRoot WE LE HE nOne Y).compile self).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ ((outRoot WE LE HE nOne Y).compile self).body.exprs, e.maxv N σ < 2 * B * B + 2) ∧
    (∀ e ∈ (outDecl self WE HE).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ (outDecl self WE HE).body.exprs, e.maxv N σ < 2 * B * B + 2) := by
  have hBB : B ≤ B * B := Nat.le_mul_self B
  have hLL := Nat.lt_two_pow_self (n := L)
  have hHH := Nat.lt_two_pow_self (n := H)
  have hN2 : N * N ≤ N * N * (2 * W + 7) := Nat.le_mul_of_pos_right _ (by omega)
  have hcm := outRoot_cmax WE LE HE nOne Y hnc hYc
  have hK : 2 * B * B + 2 = 2 * (B * B) + 2 := by rw [Nat.mul_assoc]
  have hWm0 := hWm []; have hLm0 := hLm []; have hHm0 := hHm []
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply flatDims_maxv_lt _ self N B (by omega) (by omega)
    simp only [outRoot, dimExprs, dimExprsL, csBin, sufOr, csSum, redTree, csBinDims, csSumDims,
      sufOrDims, miscDims, redDims, LoutE, OE, List.forall_mem_cons, List.forall_mem_append,
      E.maxv, E.eval, hW, hL, hH, max_lt_iff]
    split_ands <;> first | (intro x hx; simp at hx) | omega
  · intro σ hσ
    rw [hK]
    have hσ' : ∀ i ∈ σ, i < 2 * (B * B) + 2 := fun i hi => by have := hσ i hi; omega
    have hσB : ∀ i ∈ σ, i < B * B := fun i hi => by have := hσ i hi; omega
    have hWmσ := hWm σ; have hLmσ := hLm σ; have hHmσ := hHm σ
    apply compile_exprs_maxv_lt _ self N _ σ hσ' (by omega) (by omega)
    intro path dims body hp
    rcases path with _ | ⟨c, p⟩
    · simp [outRoot, leafAt] at hp
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | c <;> rcases p with _ | ⟨_, _⟩ <;>
      simp [outRoot, leafAt, leafAtL, csBin, sufOr, csSum, redTree] at hp
    · obtain ⟨-, rfl⟩ := hp
      exact csBin_exprs_maxv N (B * B) σ 3 LE WE _ L hσB (by nlinarith) (hL σ) (by omega)
        (by nlinarith) (by omega) (fun p hp => hYx σ _ _ _ _ _
          (by simp only [E.maxv]; have := getD_lt_of σ B hσ (by omega) 1; omega)
          (by simp only [E.maxv]; have := getD_lt_of σ B hσ (by omega) 2; omega)
          (by simp only [E.maxv]; omega)
          (by simp only [E.maxv]; have := getD_lt_of σ B hσ (by omega) (3 + 2); omega))
    · obtain ⟨-, rfl⟩ := hp
      exact sufOr_exprs_maxv N B σ 3 WE LE _ L hσ hB (hL σ) hLmσ (by omega) hWmσ
        (rBIN1_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ)
    · obtain ⟨-, rfl⟩ := hp
      exact sufOr_exprs_maxv N B σ 1 (.add .N (.c 1)) HE nOne H hσ hB (hH σ) hHmσ h2H
        (by simp only [E.maxv, E.eval, max_lt_iff]; omega)
        (hnx σ _ _ (by simp only [E.maxv]; have := getD_lt_of σ B hσ (by omega) (1 + 1); omega))
    · obtain ⟨-, rfl⟩ := hp
      exact misc_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ
    · obtain ⟨-, rfl⟩ := hp
      exact csSum_exprs_maxv N (B * B) σ 3 HE (startS WE HE nOne) H hσB (by nlinarith) (hH σ)
        (by omega) (by omega)
        (startS_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ nOne hnx)
    · obtain ⟨-, rfl⟩ := hp
      exact csBin_exprs_maxv N (B * B) σ 3 LE WE _ L hσB (by nlinarith) (hL σ) (by omega)
        (by nlinarith) (by omega)
        (rST_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ)
    · obtain ⟨-, rfl⟩ := hp
      exact redBody_exprs_maxv N B σ 4 LE true (oneS WE LE HE) L hσ hB (hL σ) hLmσ (by omega)
        (oneS_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ)
    · obtain ⟨-, rfl⟩ := hp
      exact redBody_exprs_maxv N B σ 2 HE false (ortS WE LE) H hσ hB (hH σ) hHmσ h2H
        (ortS_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm σ hσ)
  · apply flatDims_maxv_lt _ (self + 1) N B (by omega)
    · simp [cmax, outBody, BBody.cmax, cpy, BRef.cmax]; omega
    · simp only [dimExprs, LoutE, OE, List.forall_mem_cons, E.maxv, E.eval, hW, max_lt_iff]
      split_ands <;> first | (intro x hx; simp at hx) | omega
  · intro σ hσ
    rw [hK]
    have hσ' : ∀ i ∈ σ, i < 2 * (B * B) + 2 := fun i hi => by have := hσ i hi; omega
    apply compile_exprs_maxv_lt _ (self + 1) N _ σ hσ' (by omega)
      (by simp [cmax, outBody, BBody.cmax, cpy, BRef.cmax])
    intro path dims body hp
    rcases path with _ | ⟨c, p⟩
    · simp only [leafAt, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      exact outBody_exprs_maxv N B WE LE HE W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm self σ hσ
    · simp [leafAt] at hp
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Out
open Blk CS
theorem out_bounded (N B self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H : ℕ)
    (hW : ∀ σ, WE.eval N σ = W) (hL : ∀ σ, LE.eval N σ = L) (hH : ∀ σ, HE.eval N σ = H)
    (hHN : N * N * (2 * W + 7) + N + 1 < 2 ^ H)
    (hB : 10 < B) (h2H : 2 ^ H < B) (h2L : 2 * 2 ^ L + 3 < B) (hWB : 2 * W + 8 < B)
    (hWm : ∀ σ, WE.maxv N σ < B) (hLm : ∀ σ, LE.maxv N σ < B) (hHm : ∀ σ, HE.maxv N σ < B)
    (hnx : ∀ σ (e : E) (M : ℕ), e.maxv N σ < M → ∀ f ∈ BRef.exprs (nOne e), f.maxv N σ < M)
    (hYx : ∀ σ (eu ev ep eb : E) (M : ℕ), eu.maxv N σ < M → ev.maxv N σ < M →
      ep.maxv N σ < M → eb.maxv N σ < M → ∀ f ∈ BRef.exprs (Y eu ev ep eb), f.maxv N σ < M)
    (hnc : ∀ e, BRef.cmax (nOne e) ≤ 8) (hYc : ∀ eu ev ep eb, BRef.cmax (Y eu ev ep eb) ≤ 8) :
    (∀ e ∈ ((outRoot WE LE HE nOne Y).compile self).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ ((outRoot WE LE HE nOne Y).compile self).body.exprs, e.maxv N σ < 2 * B * B + 2) ∧
    (∀ e ∈ (outDecl self WE HE).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ (outDecl self WE HE).body.exprs, e.maxv N σ < 2 * B * B + 2)  :=
  @CommutativeRankNC.Approximation.UC.Out.out_bounded_proof N B self WE LE HE nOne Y W L H hW hL hH hHN hB h2H h2L hWB hWm hLm hHm hnx hYx hnc hYc
end CommutativeRankNC.Approximation.UC.Out
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem outRoot_rank_proof (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef) :
    rank (outRoot WE LE HE nOne Y) = outR := rfl
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Out
open Blk CS
theorem outRoot_rank (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef) :
    rank (outRoot WE LE HE nOne Y) = outR  :=
  @CommutativeRankNC.Approximation.UC.Out.outRoot_rank_proof WE LE HE nOne Y
end CommutativeRankNC.Approximation.UC.Out
end


