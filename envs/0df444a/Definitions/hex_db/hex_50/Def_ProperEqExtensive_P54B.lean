-- Prove2me | Definitions.hex_db.hex_50.Def_ProperEqExtensive_P54B
-- name    : ProperEqExtensive_P54B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T11:14:03.452788+00:00
-- url     : https://prove2.me/theorems/db50b004-f809-5138-9dab-b5cb8be2970e
-- title:
--   Lemma 5.4 circuit: polynomial-time printer library (chunk B)
-- statement:
--   Library chunk B for the polynomial-time construction of the circuit of Lemma 5.4.
--
--   It contains the following parts:
--
--   1. Proofs that the flat gate-list description of the Lemma 5.4 circuit (from chunk A) is computable in polynomial time.
--   2. The bit-string parser of encoded games and its specification.
--   3. The exact deterministic polymatrix test, computed in polynomial time.
--   4. The printer `prC4`, with `prC4 (dOf Γ) pl = encCircuit (genW Γ pl)` and its polynomial-time bound.
--
--   This chunk is a supporting library: it introduces no new mathematical objects beyond these helper encodings and lemmas.
--
--   **Formalization Note** This is a concatenation of the workspace modules `P54_t1`…`P54_t4`, `CP_t4`, `CP_t5`, the parser modules, and `Q54_*`.
-- source:
--   Lemma 5.4 of the source paper (circuit construction); supporting formalization library

import Definitions.hex_db.hex_3e.Def_ProperEqExtensive_P54A
import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.L54G.P
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG ALGP

abbrev ETL4 : List (ℚ × List ℕ) ↪ List Bool :=
  Turing.MultiTapeTM.encList (encPair Encoding.encRat CP.EL)

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem tsS_pt' {D : α → DD} {i j : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => tsS (D x) (i x) (j x)) e ETS := by
  unfold tsS; fun_prop

@[fun_prop]
theorem TLP_pt' {D : α → DD} {i j : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => TLP (D x) (i x) (j x)) e ETL4 := by
  unfold TLP; fun_prop

@[fun_prop]
theorem ra4_pt' {D : α → DD} {i j k : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => ra4 (D x) (i x) (j x) (k x)) e Encoding.encRat := by
  unfold ra4; fun_prop

@[fun_prop]
theorem rae4_pt' {D : α → DD} {i j k : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => rae4 (D x) (i x) (j x) (k x)) e Encoding.encRat := by
  unfold rae4; fun_prop

@[fun_prop]
theorem rb4_pt' {D : α → DD} {i j : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rb4 (D x) (i x) (j x)) e Encoding.encRat := by
  unfold rb4; fun_prop

@[fun_prop]
theorem rbf4_pt' {D : α → DD} {i j : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => rbf4 (D x) (i x) (j x)) e encBool := by
  unfold rbf4; fun_prop

@[fun_prop]
theorem powGI_pt' {a b k n : α → ℕ} (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => powGI (a x) (b x) (k x) (n x)) e ELG := by
  unfold powGI gMul; fun_prop

@[fun_prop]
theorem powRI_pt' {a k n : α → ℕ} (ha : ComputableInPolyTime a e encUnary)
    (hk : ComputableInPolyTime k e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => powRI (a x) (k x) (n x)) e encUnary := by
  unfold powRI; fun_prop

@[fun_prop]
theorem prodGI_pt' {a n : α → ℕ} {ss : α → List ℕ} (ha : ComputableInPolyTime a e encUnary)
    (hss : ComputableInPolyTime ss e CP.EL) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => prodGI (a x) (ss x) (n x)) e ELG := by
  unfold prodGI gMul; fun_prop

@[fun_prop]
theorem toff_pt' {tl : α → List (ℚ × List ℕ)} {n j : α → ℕ} (htl : ComputableInPolyTime tl e ETL4)
    (hn : ComputableInPolyTime n e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => toff (tl x) (n x) (j x)) e encUnary := by
  unfold toff tlen; fun_prop

@[fun_prop]
theorem termGI_pt' {a os o : α → ℕ} {t : α → ℚ × List ℕ} (ha : ComputableInPolyTime a e encUnary)
    (hos : ComputableInPolyTime os e encUnary) (ht : ComputableInPolyTime t e (encPair Encoding.encRat CP.EL))
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x => termGI (a x) (os x) (t x) (o x)) e ELG := by
  unfold termGI gC gMul gAdd; fun_prop

@[fun_prop]
theorem termsGI_pt' {a os n : α → ℕ} {tl : α → List (ℚ × List ℕ)} (ha : ComputableInPolyTime a e encUnary)
    (hos : ComputableInPolyTime os e encUnary) (htl : ComputableInPolyTime tl e ETL4)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => termsGI (a x) (os x) (tl x) (n x)) e ELG := by
  unfold termsGI; fun_prop

@[fun_prop]
theorem termsRI_pt' {a n : α → ℕ} {tl : α → List (ℚ × List ℕ)} (ha : ComputableInPolyTime a e encUnary)
    (htl : ComputableInPolyTime tl e ETL4) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => termsRI (a x) (tl x) (n x)) e encUnary := by
  unfold termsRI; fun_prop

end

end ProperEqExtensive.L54G.P
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.L54G.P
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG ALGP

section
variable (D : DD) (b : Bool) (i : ℕ)
theorem PEof_m : (PEof D b i).m = mP D i := rfl
theorem PEof_k : (PEof D b i).k = kP D i := rfl
theorem PEof_rootI : (PEof D b i).rootI = rootP D i := rfl
theorem PEof_acts : (PEof D b i).acts = actsP D i := rfl
theorem PEof_kids : (PEof D b i).kids = kidsP D i := rfl
theorem PEof_ancs : (PEof D b i).ancs = ancsP D i := rfl
theorem PEof_a0 : (PEof D b i).a0 = a0P D i := rfl
theorem PEof_decI : (PEof D b i).decI = decP D i := rfl
theorem PEof_uc : (PEof D b i).uc = ucP D i := rfl
theorem PEof_ts : (PEof D b i).ts = tsS D i := rfl
theorem PEof_R : (PEof D b i).R = RP D i := rfl
theorem PEof_ra : (PEof D b i).ra = ra4 D i := rfl
theorem PEof_rb : (PEof D b i).rb = rb4 D i := rfl
theorem PEof_rhs : (PEof D b i).rhs = rhsP D i := rfl
theorem PEof_rh1 : (PEof D b i).rh1 = rh1P D i := rfl
theorem PEof_rh2 : (PEof D b i).rh2 = rh2P D i := rfl
theorem PEof_XI : (PEof D b i).XI = fun l => 2 + offP D i + l := rfl
theorem PEof_pl : (PEof D b i).pl = b := rfl
theorem PEof_TL : (PEof D b i).TL = TLP D i := rfl
theorem PEof_rae : (PEof D b i).rae = rae4 D i := rfl
theorem PEof_rbf : (PEof D b i).rbf = rbf4 D i := rfl
end

theorem UF4_apply (P : PE) (zs n0 τ : ℕ) :
    UF4 P zs n0 τ = if P.pl then stURI P.ts n0 τ else stUgRI P.TL zs n0 τ := by
  unfold UF4; split_ifs <;> rfl

theorem cUg_fun (TL : ℕ → List (ℚ × List ℕ)) : cUg TL = fun σ => ((TL σ).map (fun x => x.2.length + 3)).sum := rfl
theorem cL4_fun (m : ℕ) (rbf rhs : ℕ → Bool) :
    cL4 m rbf rhs = fun ρ => 6 + 6 * m + (if rbf ρ then 1 else 0) + (if rhs ρ then 1 else 0) := rfl
theorem cO4_fun (R : ℕ) : cO4 R = fun _ => 6 * R + 5 := rfl

theorem LR_aux {α : Type} {e : α ↪ List Bool} {o m : α → ℕ} {c1 c2 : α → Bool}
    (ho : ComputableInPolyTime o e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hc1 : ComputableInPolyTime c1 e encBool) (hc2 : ComputableInPolyTime c2 e encBool) :
    ComputableInPolyTime (fun x => o x + 5 + 6 * m x + (if c1 x = true then 1 else 0) +
      (if c2 x = true then 1 else 0)) e encUnary := by
  fun_prop

section
variable {α : Type} {e : α ↪ List Bool}
variable {D : α → DD} {b : α → Bool} {i n zs : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hb : ComputableInPolyTime b e encBool)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hzs : ComputableInPolyTime zs e encUnary)
include hD hb hi hn hzs

@[fun_prop]
theorem UF4_pt' {τ : α → ℕ} (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => UF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (τ x)) e encUnary := by
  simp only [UF4_apply, stURI, stUgRI, offs, cU_fun, cUg_fun, PEof_m, PEof_ts, PEof_TL, PEof_pl, tlen]
  fun_prop

theorem UGI_pt' {os : α → ℕ} (hos : ComputableInPolyTime os e encUnary) :
    ComputableInPolyTime (fun x => UGI (PEof (D x) (b x) (i x)) (zs x) (os x) (n x)) e ELG := by
  have e1 : (fun x => UGI (PEof (D x) (b x) (i x)) (zs x) (os x) (n x)) = fun x =>
      if b x then stUGI (ucP (D x) (i x)) (tsS (D x) (i x)) (mP (D x) (i x)) (n x)
      else stUgGI (TLP (D x) (i x)) (zs x) (os x) (mP (D x) (i x)) (n x) := by
    funext x; rfl
  rw [e1]
  simp only [stUGI, stUgGI, offs, cU_fun, cUg_fun, gC]
  fun_prop

omit hzs in
@[fun_prop]
theorem q1_pt' : ComputableInPolyTime (fun x => q1 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  simp only [q1, cUt, sumR, cU_fun, cUg_fun, PEof_m, PEof_ts, PEof_TL, PEof_pl]; fun_prop

omit hb hn hzs in
@[fun_prop]
theorem cR4_pt' : ComputableInPolyTime (fun x => cR (mP (D x) (i x)) (kP (D x) (i x))
    (actsP (D x) (i x)) (kidsP (D x) (i x))) e encUnary := by
  simp only [cR, cV, cA_fun, cK_fun]; fun_prop

omit hb hn hzs in
@[fun_prop]
theorem cV4_pt' : ComputableInPolyTime (fun x => cV (kP (D x) (i x)) (actsP (D x) (i x))) e encUnary := by
  simp only [cV, cA_fun]; fun_prop

@[fun_prop]
theorem Wafter4_pt' {a τ : α → ℕ} (ha : ComputableInPolyTime a e encUnary) (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => Wafter (kP (D x) (i x)) (actsP (D x) (i x)) (kidsP (D x) (i x))
      (UF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (a x) (τ x)) e encUnary := by
  have h1 := cV4_pt' hD hi
  simp only [Wafter, Wnext, offs, cK_fun]
  fun_prop

@[fun_prop]
theorem WF4_pt' {τ : α → ℕ} (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => WF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (τ x)) e encUnary := by
  have h1 := q1_pt' hD hb hi hn
  have h2 := cR4_pt' hD hi
  simp only [WF4, roundsR_apply]
  simp only [PEof_m, PEof_k, PEof_acts, PEof_kids]
  fun_prop

omit hzs in
@[fun_prop]
theorem q2_pt' : ComputableInPolyTime (fun x => q2 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q1_pt' hD hb hi hn
  have h2 := cR4_pt' hD hi
  simp only [q2, PEof_m, PEof_k, PEof_acts, PEof_kids]; fun_prop

@[fun_prop]
theorem VF4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => VF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (j x)) e encUnary := by
  have h1 := q2_pt' hD hb hi hn
  simp only [VF4, VR, offs, cA_fun, PEof_acts, PEof_a0]; fun_prop

omit hzs in
@[fun_prop]
theorem q3_pt' : ComputableInPolyTime (fun x => q3 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q2_pt' hD hb hi hn
  have h2 := cV4_pt' hD hi
  simp only [q3, PEof_k, PEof_acts]; fun_prop

omit hzs in
@[fun_prop]
theorem q4_pt' : ComputableInPolyTime (fun x => q4 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q3_pt' hD hb hi hn
  simp only [q4, sumR, cD_fun, PEof_m, PEof_decI]; fun_prop

omit hzs in
@[fun_prop]
theorem q5_pt' : ComputableInPolyTime (fun x => q5 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q4_pt' hD hb hi hn
  simp only [q5, sumR, cS_fun, PEof_m, PEof_ancs]; fun_prop

omit hzs in
@[fun_prop]
theorem q5'_pt' : ComputableInPolyTime (fun x => q5' (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q5_pt' hD hb hi hn
  simp only [q5', PEof_m]; fun_prop

omit hzs in
@[fun_prop]
theorem q6_pt' : ComputableInPolyTime (fun x => q6 (PEof (D x) (b x) (i x)) (n x)) e encUnary := by
  have h1 := q5'_pt' hD hb hi hn
  simp only [q6, sumR, cL4_fun, PEof_m, PEof_R, PEof_rbf, PEof_rhs]; fun_prop

@[fun_prop]
theorem DF4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => DF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (j x)) e encUnary := by
  have h1 := q3_pt' hD hb hi hn
  simp only [DF4, DR, offs, cD_fun, PEof_decI]; fun_prop

@[fun_prop]
theorem SF4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => SF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (j x)) e encUnary := by
  have h1 := q4_pt' hD hb hi hn
  simp only [SF4, SR, offs, cS_fun, PEof_ancs, PEof_rootI]; fun_prop

omit hzs in
@[fun_prop]
theorem FF4_pt' {os : α → ℕ} (hos : ComputableInPolyTime os e encUnary) :
    ComputableInPolyTime (fun x => FF4 (PEof (D x) (b x) (i x)) (os x) (n x)) e encUnary := by
  have h1 := q5_pt' hD hb hi hn
  simp only [FF4, PEof_m]; fun_prop

omit hzs in
theorem offL4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => offs (cL4 (mP (D x) (i x)) (rbf4 (D x) (i x)) (rhsP (D x) (i x)))
      (q5' (PEof (D x) (b x) (i x)) (n x)) (j x)) e encUnary := by
  have h1 := q5'_pt' hD hb hi hn
  simp only [offs, cL4_fun]; fun_prop

omit hzs in
@[fun_prop]
theorem LF4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => LF4 (PEof (D x) (b x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := offL4_pt' hD hb hi hn hj
  simp only [LF4, LR4, bI, hI, PEof_m, PEof_rbf, PEof_rhs]
  exact LR_aux h1 (by fun_prop) (by fun_prop) (by fun_prop)

omit hzs in
@[fun_prop]
theorem OF4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => OF4 (PEof (D x) (b x) (i x)) (n x) (j x)) e encUnary := by
  have h1 := q6_pt' hD hb hi hn
  simp only [OF4, offs, cO4_fun, PEof_R]; fun_prop

end

end ProperEqExtensive.L54G.P
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.L54G.P
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG ALGP

def Wr4 (P : PE) (zs n0 r τ : ℕ) : ℕ :=
  if r = 0 then UF4 P zs n0 τ else
    Wafter P.k P.acts P.kids (UF4 P zs n0) (q1 P n0 + (r - 1) * cR P.m P.k P.acts P.kids) τ

def rnd4 (P : PE) (zs n0 r : ℕ) : List G :=
  vGI P.k P.acts P.a0 (Wr4 P zs n0 r) (q1 P n0 + r * cR P.m P.k P.acts P.kids) ++
      wGI P.m P.kids (UF4 P zs n0) (VR P.acts P.a0 (Wr4 P zs n0 r) (q1 P n0 + r * cR P.m P.k P.acts P.kids))
        (q1 P n0 + r * cR P.m P.k P.acts P.kids + cV P.k P.acts)

theorem roundsGI_Wr4 (P : PE) (zs n0 : ℕ) :
    roundsGI P.m P.k P.acts P.a0 P.kids (UF4 P zs n0) (UF4 P zs n0) P.m (q1 P n0) =
    (List.range P.m).flatMap (rnd4 P zs n0) := by
  rw [roundsGI_eq]
  rfl

def rowE4 (P : PE) (zs os eg n0 ρ : ℕ) : List G :=
  rowGI4 P.m zs os eg (FF4 P os n0) P.ra P.rae P.rb P.rbf P.rhs P.rh1 P.rh2 P.XI (SF4 P zs n0) ρ
    (offs (cL4 P.m P.rbf P.rhs) (q5' P n0) ρ)
def oE4 (P : PE) (zs os eg n0 σ : ℕ) : List G :=
  oGI4 zs os eg P.ra P.rae P.XI P.R (LF4 P n0) σ (offs (cO4 P.R) (q6 P n0) σ)

theorem playerGI4_split (P : PE) (zs os eg hh n0 : ℕ) : playerGI4 P zs os eg hh n0 =
    UGI P zs os n0 ++ (List.range P.m).flatMap (rnd4 P zs n0) ++
    vGI P.k P.acts P.a0 (WF4 P zs n0) (q2 P n0) ++ dGI P.m P.decI (VF4 P zs n0) (WF4 P zs n0) ++
    sGI P.m P.ancs (WF4 P zs n0) (DF4 P zs n0) P.rootI (q4 P n0) ++
    powGI os hh P.m (q5 P n0) ++
    (List.range P.R).flatMap (rowE4 P zs os eg n0) ++ (List.range P.m).flatMap (oE4 P zs os eg n0) := by
  rw [playerGI4, roundsGI_Wr4]; rfl

def rowG4' (zs os eg F : ℕ) (rb : ℚ) (ts tse : List (ℚ × ℕ)) (m : ℕ) (rbf rhs : Bool) (s1 s2 o : ℕ) :
    List G :=
  gC (-rb) :: (linGI o ts (o + 1) ++
    (linGI zs tse (o + 1 + 3 * m) ++
    (gMul eg (linRI zs m (o + 1 + 3 * m)) :: gAdd (linRI o m (o + 1)) (o + 1 + 6 * m) ::
    ((if rbf then [gAdd (o + 2 + 6 * m) F] else []) ++
    (gMax (o + 2 + 6 * m + (if rbf then 1 else 0)) zs ::
    ((if rhs then [gSub s2 s1] else []) ++
      [gMax (if rhs then o + 4 + 6 * m + (if rbf then 1 else 0) else os) zs,
       gMin (o + 4 + 6 * m + (if rbf then 1 else 0) + (if rhs then 1 else 0))
         (o + 3 + 6 * m + (if rbf then 1 else 0))]))))))

theorem rowE4_eq (P : PE) (zs os eg n0 ρ : ℕ) : rowE4 P zs os eg n0 ρ =
    rowG4' zs os eg (FF4 P os n0) (P.rb ρ) ((List.range P.m).map (fun l => (P.ra ρ l, P.XI l)))
      ((List.range P.m).map (fun l => (P.rae ρ l, P.XI l))) P.m (P.rbf ρ) (P.rhs ρ)
      (SF4 P zs n0 (P.rh1 ρ)) (SF4 P zs n0 (P.rh2 ρ)) (offs (cL4 P.m P.rbf P.rhs) (q5' P n0) ρ) := rfl

def oG4' (zs os eg : ℕ) (ts tse : List (ℚ × ℕ)) (xi R o : ℕ) : List G :=
  linGI zs ts o ++ (linGI zs tse (o + 3 * R) ++
    [gMul eg (linRI zs R (o + 3 * R)), gAdd (linRI zs R o) (o + 6 * R), gSub xi (o + 6 * R + 1),
     gMin (o + 6 * R + 2) os, gMax (o + 6 * R + 3) zs])

theorem oE4_eq (P : PE) (zs os eg n0 σ : ℕ) : oE4 P zs os eg n0 σ =
    oG4' zs os eg ((List.range P.R).map (fun ρ => (P.ra ρ σ, LF4 P n0 ρ)))
      ((List.range P.R).map (fun ρ => (P.rae ρ σ, LF4 P n0 ρ))) (P.XI σ) P.R
      (offs (cO4 P.R) (q6 P n0) σ) := rfl

def oA4 (D : DD) (b : Bool) (i n j : ℕ) : ℕ := offs (cA (actsP D i)) (q2 (PEof D b i) n) j
def oS4 (D : DD) (b : Bool) (i n j : ℕ) : ℕ := offs (cS (ancsP D i)) (q4 (PEof D b i) n) j

def vB4 (D : DD) (b : Bool) (i zs n j : ℕ) : List G :=
  fmaxGI (WF4 (PEof D b i) zs n (a0P D i j)) ((actsP D i j).map (WF4 (PEof D b i) zs n))
    (oA4 D b i n j)

def sB4 (D : DD) (b : Bool) (i zs n σ : ℕ) : List G :=
  linGI (WF4 (PEof D b i) zs n (rootP D i)) ((ancsP D i σ).map (fun τ => ((-1 : ℚ), DF4 (PEof D b i) zs n τ)))
    (oS4 D b i n σ)

def rowMap4 (D : DD) (i ρ : ℕ) : List (ℚ × ℕ) :=
  (List.range (mP D i)).map (fun l => (ra4 D i ρ l, 2 + offP D i + l))
def rowMapE4 (D : DD) (i ρ : ℕ) : List (ℚ × ℕ) :=
  (List.range (mP D i)).map (fun l => (rae4 D i ρ l, 2 + offP D i + l))
def oMap4 (D : DD) (b : Bool) (i n σ : ℕ) : List (ℚ × ℕ) :=
  (List.range (RP D i)).map (fun ρ => (ra4 D i ρ σ, LF4 (PEof D b i) n ρ))
def oMapE4 (D : DD) (b : Bool) (i n σ : ℕ) : List (ℚ × ℕ) :=
  (List.range (RP D i)).map (fun ρ => (rae4 D i ρ σ, LF4 (PEof D b i) n ρ))

theorem rowE4_eqD (D : DD) (b : Bool) (i zs os eg n0 ρ : ℕ) : rowE4 (PEof D b i) zs os eg n0 ρ =
    rowG4' zs os eg (FF4 (PEof D b i) os n0) (rb4 D i ρ) (rowMap4 D i ρ) (rowMapE4 D i ρ) (mP D i) (rbf4 D i ρ)
      (rhsP D i ρ) (SF4 (PEof D b i) zs n0 (rh1P D i ρ)) (SF4 (PEof D b i) zs n0 (rh2P D i ρ))
      (offs (cL4 (mP D i) (rbf4 D i) (rhsP D i)) (q5' (PEof D b i) n0) ρ) := rfl

theorem oE4_eqD (D : DD) (b : Bool) (i zs os eg n0 σ : ℕ) : oE4 (PEof D b i) zs os eg n0 σ =
    oG4' zs os eg (oMap4 D b i n0 σ) (oMapE4 D b i n0 σ) (2 + offP D i + σ) (RP D i)
      (offs (cO4 (RP D i)) (q6 (PEof D b i) n0) σ) := rfl

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem rowG4'_pt' {zs os eg F m s1 s2 o : α → ℕ} {rb : α → ℚ} {ts tse : α → List (ℚ × ℕ)}
    {rbf rhs : α → Bool}
    (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) (hF : ComputableInPolyTime F e encUnary)
    (hrb : ComputableInPolyTime rb e Encoding.encRat) (hts : ComputableInPolyTime ts e ETS)
    (htse : ComputableInPolyTime tse e ETS)
    (hm : ComputableInPolyTime m e encUnary) (hrbf : ComputableInPolyTime rbf e encBool)
    (hrhs : ComputableInPolyTime rhs e encBool)
    (hs1 : ComputableInPolyTime s1 e encUnary) (hs2 : ComputableInPolyTime s2 e encUnary)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x => rowG4' (zs x) (os x) (eg x) (F x) (rb x) (ts x) (tse x) (m x) (rbf x)
      (rhs x) (s1 x) (s2 x) (o x)) e ELG := by
  unfold rowG4' gC gMax gSub gMin gMul gAdd
  fun_prop

@[fun_prop]
theorem oG4'_pt' {zs os eg xi R o : α → ℕ} {ts tse : α → List (ℚ × ℕ)}
    (hzs : ComputableInPolyTime zs e encUnary) (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary)
    (hts : ComputableInPolyTime ts e ETS) (htse : ComputableInPolyTime tse e ETS)
    (hxi : ComputableInPolyTime xi e encUnary)
    (hR : ComputableInPolyTime R e encUnary) (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x => oG4' (zs x) (os x) (eg x) (ts x) (tse x) (xi x) (R x) (o x)) e ELG := by
  unfold oG4' gSub gMin gMax gMul gAdd
  fun_prop

variable {D : α → DD} {b : α → Bool} {i n zs : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hb : ComputableInPolyTime b e encBool)
    (hi : ComputableInPolyTime i e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hzs : ComputableInPolyTime zs e encUnary)
include hD hb hi hn hzs

@[fun_prop]
theorem Wr4_pt' {r τ : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => Wr4 (PEof (D x) (b x) (i x)) (zs x) (n x) (r x) (τ x)) e encUnary := by
  have h1 := q1_pt' hD hb hi hn
  have h2 := cR4_pt' hD hi
  simp only [Wr4, PEof_m, PEof_k, PEof_acts, PEof_kids]
  fun_prop

@[fun_prop]
theorem VRr4_pt' {r a j : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => VR (actsP (D x) (i x)) (a0P (D x) (i x))
      (Wr4 (PEof (D x) (b x) (i x)) (zs x) (n x) (r x)) (a x) (j x)) e encUnary := by
  simp only [VR, offs, cA_fun]
  fun_prop

@[fun_prop]
theorem vGIr4_pt' {r a : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => vGI (kP (D x) (i x)) (actsP (D x) (i x)) (a0P (D x) (i x))
      (Wr4 (PEof (D x) (b x) (i x)) (zs x) (n x) (r x)) (a x)) e ELG := by
  simp only [vGI, offs, cA_fun]
  fun_prop

@[fun_prop]
theorem wGIr4_pt' {r a c : α → ℕ} (hr : ComputableInPolyTime r e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun x => wGI (mP (D x) (i x)) (kidsP (D x) (i x))
      (UF4 (PEof (D x) (b x) (i x)) (zs x) (n x))
      (VR (actsP (D x) (i x)) (a0P (D x) (i x)) (Wr4 (PEof (D x) (b x) (i x)) (zs x) (n x) (r x)) (a x))
      (c x)) e ELG := by
  simp only [wGI, offs, cK_fun, gC]
  fun_prop

@[fun_prop]
theorem rnd4_pt' {r : α → ℕ} (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => rnd4 (PEof (D x) (b x) (i x)) (zs x) (n x) (r x)) e ELG := by
  have h1 := q1_pt' hD hb hi hn
  have h2 := cR4_pt' hD hi
  have h3 := cV4_pt' hD hi
  simp only [rnd4, PEof_m, PEof_k, PEof_acts, PEof_a0, PEof_kids]
  fun_prop

theorem rounds4_pt : ComputableInPolyTime (fun x => (List.range (mP (D x) (i x))).flatMap
    (rnd4 (PEof (D x) (b x) (i x)) (zs x) (n x))) e ELG := by
  fun_prop

omit hzs in
@[fun_prop]
theorem offA4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => oA4 (D x) (b x) (i x) (n x) (j x)) e encUnary := by
  have h1 := q2_pt' hD hb hi hn
  simp only [oA4, offs, cA_fun]; fun_prop

@[fun_prop]
theorem vB4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => vB4 (D x) (b x) (i x) (zs x) (n x) (j x)) e ELG := by
  unfold vB4
  fun_prop

theorem vF4_pt : ComputableInPolyTime (fun x => vGI (PEof (D x) (b x) (i x)).k (PEof (D x) (b x) (i x)).acts
    (PEof (D x) (b x) (i x)).a0 (WF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (q2 (PEof (D x) (b x) (i x)) (n x)))
    e ELG := by
  have : (fun x => vGI (PEof (D x) (b x) (i x)).k (PEof (D x) (b x) (i x)).acts
    (PEof (D x) (b x) (i x)).a0 (WF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (q2 (PEof (D x) (b x) (i x)) (n x))) =
      fun x => (List.range (kP (D x) (i x))).flatMap (vB4 (D x) (b x) (i x) (zs x) (n x)) := rfl
  rw [this]
  fun_prop

theorem dF4_pt : ComputableInPolyTime (fun x => dGI (PEof (D x) (b x) (i x)).m (PEof (D x) (b x) (i x)).decI
    (VF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (WF4 (PEof (D x) (b x) (i x)) (zs x) (n x))) e ELG := by
  simp only [dGI, gSub, PEof_m, PEof_decI]
  fun_prop

omit hzs in
@[fun_prop]
theorem offS4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => oS4 (D x) (b x) (i x) (n x) (j x)) e encUnary := by
  have h1 := q4_pt' hD hb hi hn
  simp only [oS4, offs, cS_fun]; fun_prop

@[fun_prop]
theorem sB4_pt' {j : α → ℕ} (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => sB4 (D x) (b x) (i x) (zs x) (n x) (j x)) e ELG := by
  unfold sB4
  fun_prop

theorem sF4_pt : ComputableInPolyTime (fun x => sGI (PEof (D x) (b x) (i x)).m (PEof (D x) (b x) (i x)).ancs
    (WF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (DF4 (PEof (D x) (b x) (i x)) (zs x) (n x))
    (PEof (D x) (b x) (i x)).rootI (q4 (PEof (D x) (b x) (i x)) (n x))) e ELG := by
  have : (fun x => sGI (PEof (D x) (b x) (i x)).m (PEof (D x) (b x) (i x)).ancs
    (WF4 (PEof (D x) (b x) (i x)) (zs x) (n x)) (DF4 (PEof (D x) (b x) (i x)) (zs x) (n x))
    (PEof (D x) (b x) (i x)).rootI (q4 (PEof (D x) (b x) (i x)) (n x))) =
      fun x => (List.range (mP (D x) (i x))).flatMap (sB4 (D x) (b x) (i x) (zs x) (n x)) := rfl
  rw [this]
  fun_prop

omit hzs in
theorem pF4_pt {os hh : α → ℕ} (hos : ComputableInPolyTime os e encUnary) (hhh : ComputableInPolyTime hh e encUnary) :
    ComputableInPolyTime (fun x => powGI (os x) (hh x) (PEof (D x) (b x) (i x)).m
      (q5 (PEof (D x) (b x) (i x)) (n x))) e ELG := by
  have h1 := q5_pt' hD hb hi hn
  simp only [PEof_m]
  fun_prop

omit hb hn hzs in
@[fun_prop]
theorem rowMap4_pt' {ρ : α → ℕ} (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => rowMap4 (D x) (i x) (ρ x)) e ETS := by
  unfold rowMap4; fun_prop

omit hb hn hzs in
@[fun_prop]
theorem rowMapE4_pt' {ρ : α → ℕ} (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => rowMapE4 (D x) (i x) (ρ x)) e ETS := by
  unfold rowMapE4; fun_prop

theorem SF4h_pt' {ρ : α → ℕ} (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => SF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (rh1P (D x) (i x) (ρ x))) e encUnary ∧
    ComputableInPolyTime (fun x => SF4 (PEof (D x) (b x) (i x)) (zs x) (n x) (rh2P (D x) (i x) (ρ x))) e encUnary := by
  have h1 : ComputableInPolyTime (fun x => rh1P (D x) (i x) (ρ x)) e encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun x => rh2P (D x) (i x) (ρ x)) e encUnary := by fun_prop
  exact ⟨SF4_pt' hD hb hi hn hzs h1, SF4_pt' hD hb hi hn hzs h2⟩

@[fun_prop]
theorem rowE4_pt' {os eg ρ : α → ℕ} (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) (hρ : ComputableInPolyTime ρ e encUnary) :
    ComputableInPolyTime (fun x => rowE4 (PEof (D x) (b x) (i x)) (zs x) (os x) (eg x) (n x) (ρ x)) e ELG := by
  have h1 := offL4_pt' hD hb hi hn hρ
  have hF := FF4_pt' hD hb hi hn hos
  have h2 := rowMap4_pt' hD hi hρ
  have h2e := rowMapE4_pt' hD hi hρ
  have h3 : ComputableInPolyTime (fun x => rb4 (D x) (i x) (ρ x)) e Encoding.encRat := rb4_pt' hD hi hρ
  have h4 : ComputableInPolyTime (fun x => rhsP (D x) (i x) (ρ x)) e encBool := rhsP_pt' hD hi hρ
  have h4b : ComputableInPolyTime (fun x => rbf4 (D x) (i x) (ρ x)) e encBool := rbf4_pt' hD hi hρ
  have h56 := SF4h_pt' hD hb hi hn hzs hρ
  have h8 : ComputableInPolyTime (fun x => mP (D x) (i x)) e encUnary := mP_pt' hD hi
  have := rowG4'_pt' hzs hos heg hF h3 h2 h2e h8 h4b h4 h56.1 h56.2 h1
  simp only [rowE4_eqD]
  exact this

omit hzs in
theorem offO4_pt' {σ : α → ℕ} (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => offs (cO4 (RP (D x) (i x))) (q6 (PEof (D x) (b x) (i x)) (n x)) (σ x))
      e encUnary := by
  have h1 := q6_pt' hD hb hi hn
  simp only [offs, cO4_fun]
  fun_prop

omit hzs in
@[fun_prop]
theorem oMap4_pt' {σ : α → ℕ} (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => oMap4 (D x) (b x) (i x) (n x) (σ x)) e ETS := by
  unfold oMap4; fun_prop

omit hzs in
@[fun_prop]
theorem oMapE4_pt' {σ : α → ℕ} (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => oMapE4 (D x) (b x) (i x) (n x) (σ x)) e ETS := by
  unfold oMapE4; fun_prop

@[fun_prop]
theorem oE4_pt' {os eg σ : α → ℕ} (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) (hσ : ComputableInPolyTime σ e encUnary) :
    ComputableInPolyTime (fun x => oE4 (PEof (D x) (b x) (i x)) (zs x) (os x) (eg x) (n x) (σ x)) e ELG := by
  have h1 := offO4_pt' hD hb hi hn hσ
  have h2 := oMap4_pt' hD hb hi hn hσ
  have h2e := oMapE4_pt' hD hb hi hn hσ
  have h3 : ComputableInPolyTime (fun x => 2 + offP (D x) (i x) + σ x) e encUnary := by
    have := offP_pt' hD hi; fun_prop
  have h4 : ComputableInPolyTime (fun x => RP (D x) (i x)) e encUnary := RP_pt' hD hi
  have := oG4'_pt' hzs hos heg h2 h2e h3 h4 h1
  simp only [oE4_eqD]
  exact this

theorem rows4F_pt {os eg : α → ℕ} (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) :
    ComputableInPolyTime (fun x => (List.range (RP (D x) (i x))).flatMap
      (rowE4 (PEof (D x) (b x) (i x)) (zs x) (os x) (eg x) (n x))) e ELG := by
  fun_prop

theorem outs4F_pt {os eg : α → ℕ} (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) :
    ComputableInPolyTime (fun x => (List.range (mP (D x) (i x))).flatMap
      (oE4 (PEof (D x) (b x) (i x)) (zs x) (os x) (eg x) (n x))) e ELG := by
  fun_prop

theorem playerGI4_pt {os eg hh : α → ℕ} (hos : ComputableInPolyTime os e encUnary)
    (heg : ComputableInPolyTime eg e encUnary) (hhh : ComputableInPolyTime hh e encUnary) :
    ComputableInPolyTime (fun x => playerGI4 (PEof (D x) (b x) (i x)) (zs x) (os x) (eg x) (hh x) (n x)) e ELG := by
  have h1 := UGI_pt' hD hb hi hn hzs hos
  have h2 := rounds4_pt hD hb hi hn hzs
  have h3 := vF4_pt hD hb hi hn hzs
  have h4 := dF4_pt hD hb hi hn hzs
  have h5 := sF4_pt hD hb hi hn hzs
  have h5' := pF4_pt hD hb hi hn hos hhh
  have h6 := rows4F_pt hD hb hi hn hzs hos heg
  have h7 := outs4F_pt hD hb hi hn hzs hos heg
  simp only [playerGI4_split]
  open ComputableInPolyTime in
  exact listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' h1 h2) h3)
    h4) h5) h5') h6) h7

end

end ProperEqExtensive.L54G.P
end

section
namespace ALGP
open Turing.MultiTapeTM
open ProperEqExtensive.ALG
open CoupledMinMaxHardness.Codec

section
variable {β : Type}

def tv (val : List Bool → β) (w : List Bool) : Bool × β := (w.headD false, val w.tail)
def tr (rest : List Bool → List Bool) (w : List Bool) : List Bool := if w.headD false then rest w.tail else w
def tl (val : List Bool → β) (rest : List Bool → List Bool) (w : List Bool) : List β × List Bool :=
  (((LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).1.filter (fun p => p.1)).map
    (fun p => p.2), (LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).2.tail)

theorem tl_iter1 {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[xs.length]
      (acc, xs.flatMap (fun a => true :: enc a) ++ r) = (acc ++ xs.map (fun a => (true, g a)), r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, LinearChoresCLS.Codec.pstep,
      tv, tr, List.headD_cons, List.tail_cons, if_true, hval, hrest]
    rw [ih]; simp

theorem tl_iter2 (val : List Bool → β) (rest : List Bool → List Bool) (n : ℕ)
    (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[n] (acc, false :: r) =
      (acc ++ List.replicate n (false, val r), false :: r) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [LinearChoresCLS.Codec.pstep, tv, tr, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false]
    rw [ih]; simp [List.replicate_succ]

theorem tl_spec {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (r : List Bool) :
    tl val rest (ProperEqExtensive.encList enc xs ++ r) = (xs.map g, r) := by
  have hw : ProperEqExtensive.encList enc xs ++ r = xs.flatMap (fun a => true :: enc a) ++ (false :: r) := by
    simp [ProperEqExtensive.encList]
  have hlen : xs.length ≤ (ProperEqExtensive.encList enc xs ++ r).length := by
    rw [hw, List.length_append]
    have : xs.length ≤ (xs.flatMap (fun a => true :: enc a)).length := by
      clear hw
      induction xs with
      | nil => simp
      | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    omega
  obtain ⟨n, hn⟩ : ∃ n, (ProperEqExtensive.encList enc xs ++ r).length = n + xs.length :=
    ⟨(ProperEqExtensive.encList enc xs ++ r).length - xs.length, by omega⟩
  unfold tl LinearChoresCLS.Codec.parseN
  rw [hn, Function.iterate_add_apply, hw, tl_iter1 val rest enc g hval hrest, tl_iter2]
  simp [List.filter_append, List.filter_map, Function.comp_def]

theorem tr_le (rest : List Bool → List Bool) (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (tr rest w).length ≤ w.length := by
  unfold tr
  cases w with
  | nil => simp
  | cons b w => cases b <;> simp; exact (h w).trans (by simp)

theorem tl_pt {encB : β ↪ List Bool} (val : List Bool → β) (rest : List Bool → List Bool)
    (hval : ComputableTidilyInPolyTime val Turing.MultiTapeTM.encBits encB)
    (hrest : ComputableTidilyInPolyTime rest Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (hshrink : ∀ w, (rest w).length ≤ w.length) :
    ComputableInPolyTime (tl val rest) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList encB) Turing.MultiTapeTM.encBits) := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  have htv : ComputableTidilyInPolyTime (tv val) Turing.MultiTapeTM.encBits (encPair encBool encB) :=
    hh.prod (hval.comp ComputableTidilyInPolyTime.bitsTail)
  have htr : ComputableTidilyInPolyTime (tr rest) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    unfold tr
    exact ComputableTidilyInPolyTime.cond hh (hrest.comp ComputableTidilyInPolyTime.bitsTail)
      ComputableTidilyInPolyTime.id'
  have hp := LinearChoresCLS.Codec.parseN_poly (tv val) (tr rest) htv htr (tr_le rest hshrink)
    (count := fun w : List Bool => w.length) (word := fun w => w)
    ComputableTidilyInPolyTime.length_bits ComputableTidilyInPolyTime.id'
  have hP : ComputableInPolyTime (fun w : List Bool =>
      LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList (encPair encBool encB)) Turing.MultiTapeTM.encBits) :=
    .of_tidy hp
  unfold tl
  fun_prop

end

def optV (w : List Bool) : ℕ := if w.headD false then natV w.tail + 1 else 0
def optR (w : List Bool) : List Bool := if w.headD false then natR w.tail else w.tail
def optG : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

theorem optV_spec (o : Option ℕ) (r : List Bool) : optV (ProperEqExtensive.encOptNat o ++ r) = optG o := by
  cases o with
  | none => simp [optV, ProperEqExtensive.encOptNat, optG]
  | some n =>
    simp only [optV, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true, optG]
    rw [show natV (ProperEqExtensive.encNat n ++ r) = n from natV_spec n r]

theorem optR_spec (o : Option ℕ) (r : List Bool) : optR (ProperEqExtensive.encOptNat o ++ r) = r := by
  cases o with
  | none => simp [optR, ProperEqExtensive.encOptNat]
  | some n =>
    simp only [optR, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true]
    exact natR_spec n r

theorem optR_le (w : List Bool) : (optR w).length ≤ w.length := by
  unfold optR
  split_ifs
  · exact (natR_le _).trans (by simp)
  · simp

theorem optV_tidy : ComputableTidilyInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool => natV w.tail) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := .of_tidy (natV_tidy.comp ComputableTidilyInPolyTime.bitsTail)
  have : ComputableInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    unfold optV; fun_prop
  exact this.tidy

theorem optR_tidy : ComputableTidilyInPolyTime optR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  unfold optR
  exact ComputableTidilyInPolyTime.cond hh (natR_tidy.comp ComputableTidilyInPolyTime.bitsTail)
    ComputableTidilyInPolyTime.bitsTail

def pA (w : List Bool) : List Bool := natR (natR w)
def pP1 (w : List Bool) : List ℕ × List Bool := tl natV natR (natR (pA w))
def pP2 (w : List Bool) : List ℕ × List Bool := tl optV optR (pP1 w).2
def pUs (w : List Bool) : List ℚ := (tl ratV ratR (pP2 w).2).1

def parseD (w : List Bool) : Data :=
  (min (pUs w).length (natV (pA w)), (pP1 w).1.map (fun p => min (pUs w).length p),
    (pP2 w).1.map (fun o => min ((pP1 w).1.length + 1) o), pUs w)

abbrev ELN : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat

theorem pA_pt : ComputableInPolyTime pA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  .of_tidy (by unfold pA; exact natR_tidy.comp natR_tidy)

theorem pP1_pt : ComputableInPolyTime pP1 Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt natV natR natV_tidy natR_tidy natR_le
  have h2 := h.comp (ComputableInPolyTime.of_tidy natR_tidy |>.comp pA_pt)
  exact h2

theorem pP2_pt : ComputableInPolyTime pP2 Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := tl_pt optV optR optV_tidy optR_tidy optR_le
  have h2 := h.comp (ComputableInPolyTime.snd' pP1_pt)
  exact h2

theorem pUs_pt : ComputableInPolyTime pUs Turing.MultiTapeTM.encBits EQ := by
  have h := tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le
  have h2 := ComputableInPolyTime.fst' (h.comp (ComputableInPolyTime.snd' pP2_pt))
  exact h2

attribute [local irreducible] pA pP1 pP2 pUs natV tl

theorem parseD_pt : ComputableInPolyTime parseD Turing.MultiTapeTM.encBits DE := by
  have h1 := pA_pt
  have h2 := pP1_pt
  have h3 := pP2_pt
  have h4 := pUs_pt
  have h5 : ComputableInPolyTime (fun w => natV (pA w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := (ComputableInPolyTime.of_tidy natV_tidy).comp pA_pt
  unfold parseD
  fun_prop

theorem pnatV (n : ℕ) (r : List Bool) : natV (ProperEqExtensive.encNat n ++ r) = n := natV_spec n r
theorem pnatR (n : ℕ) (r : List Bool) : natR (ProperEqExtensive.encNat n ++ r) = r := natR_spec n r
theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r

theorem parseD_spec (T : ProperEqExtensive.TFDP) (u : Fin T.m → ℚ) :
    parseD (T.enc ++ ProperEqExtensive.encRatVec u) = dataOf T u := by
  have hU : tl ratV ratR (ProperEqExtensive.encList ProperEqExtensive.encRat (List.ofFn u)) =
      (List.ofFn u, []) := by
    simpa using tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR (List.ofFn u) []
  simp only [ProperEqExtensive.TFDP.enc, ProperEqExtensive.encRatVec, List.append_assoc, parseD,
    pUs, pP2, pP1, pA, pnatR, pnatV,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec, hU, List.map_id,
    List.length_ofFn, List.map_ofFn, dataOf]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Nat.min_eq_right T.root.2.le
  · simp only
    congr 1
    funext j
    exact Nat.min_eq_right (T.parent j).2.le
  · simp only
    congr 1
    funext σ
    simp only [Function.comp]
    cases T.dec σ with
    | none => simp [optG, decN]
    | some j => simp [optG, decN]

def termB (t : Bool × ℕ) : List Bool :=
  true :: ((if t.1 then ProperEqExtensive.encRat (-1) else ProperEqExtensive.encRat 1) ++
    ProperEqExtensive.encNat t.2)
def rowB (l : List (Bool × ℕ)) : List Bool := l.flatMap termB ++ [false]
def outB (X : List (List (Bool × ℕ))) : List Bool := X.flatMap (fun l => true :: rowB l) ++ [false]

theorem outB_eq (X : List (List (Bool × ℕ))) :
    outB X = ProperEqExtensive.encList ProperEqExtensive.encPolyTerms (X.map (List.map termQ)) := by
  simp only [outB, rowB, ProperEqExtensive.encList, ProperEqExtensive.encPolyTerms, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro l _
  congr 2
  apply List.flatMap_congr
  intro t _
  rcases t with ⟨_ | _, n⟩ <;> simp [termB, termQ]

theorem nat_tp : ComputableTidilyInPolyTime ProperEqExtensive.encNat Turing.MultiTapeTM.encNat
    Turing.MultiTapeTM.encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame fun _ => rfl)

theorem termB_pt : ComputableInPolyTime termB ET Turing.MultiTapeTM.encBits := by
  have h1 : ComputableInPolyTime (fun t : Bool × ℕ => ProperEqExtensive.encNat t.2) ET
      Turing.MultiTapeTM.encBits :=
    .of_tidy (nat_tp.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.snd _ _)))
  unfold termB
  fun_prop

theorem rowB_pt : ComputableInPolyTime rowB ETL Turing.MultiTapeTM.encBits := by
  have h := termB_pt
  have h2 : ComputableInPolyTime (fun l : List (Bool × ℕ) => l.flatMap termB) ETL
      Turing.MultiTapeTM.encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ t => termB t)
      ComputableInPolyTime.id' (by fun_prop)
  unfold rowB
  fun_prop

theorem outB_pt : ComputableInPolyTime outB EX Turing.MultiTapeTM.encBits := by
  have h := rowB_pt
  have h2 : ComputableInPolyTime (fun X : List (List (Bool × ℕ)) => X.flatMap (fun l => true :: rowB l)) EX
      Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ l => true :: rowB l)
      ComputableInPolyTime.id'
    fun_prop
  unfold outB
  fun_prop

def algA (w : List Bool) : List Bool := outB (Xf (parseD w))

theorem algA_pt : ComputableInPolyTime algA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h := outB_pt.comp (Xf_pt.comp parseD_pt)
  exact h

end ALGP
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.PPADRed.CP
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG ALGP

theorem CPl_eq (P : PD) : CPl P = (playerGI P 0 0 0).length := (playerGI_len P 0 0 0).symm

def own (D : DD) (p : ℕ) : ℕ :=
  ((List.range (nP D)).filter (fun i => decide (1 + offP D i ≤ p) && decide (p < 1 + offP D i + mP D i))).headD (nP D)

def outJ (D : DD) (p j : ℕ) : ℕ :=
  if j < nP D then (if p - 1 - offP D j < mP D j then
    OF (PDof D j) (baseP (dimP D) (PDof D) j) (p - 1 - offP D j) else 0) else 0

theorem outI_eq (D : DD) (p : ℕ) : outI D p = outJ D p (own D p) := rfl

def printG (g : G) : List Bool :=
  if g.1 = 0 then ProperEqExtensive.encNat 0 ++ ProperEqExtensive.encNat g.2.2.1
  else if g.1 = 1 then ProperEqExtensive.encNat 1 ++ CoupledMinMaxHardness.encRat g.2.1
  else ProperEqExtensive.encNat (if g.1 ≤ 6 then g.1 else 6) ++ ProperEqExtensive.encNat g.2.2.1 ++
    ProperEqExtensive.encNat g.2.2.2

theorem printG_eq (g : G) : printG g = encGate (tg g) := by
  rcases g with ⟨_ | _ | _ | _ | _ | _ | _ | k, q, a, b⟩ <;>
    simp [printG, tg, encGate, ProperEqExtensive.encRat, CoupledMinMaxHardness.encRat,
      ProperEqExtensive.encInt, CoupledMinMaxHardness.encInt, ProperEqExtensive.encNat,
      CoupledMinMaxHardness.encNat]
  rw [if_neg (by omega)]

def prC (D : DD) : List Bool :=
  ProperEqExtensive.encNat (1 + dimP D) ++ (ProperEqExtensive.encNat (1 + dimP D) ++
    ((genGI (dimP D) (nP D) (PDof D)).flatMap (fun g => true :: printG g) ++ [false]) ++
    (((List.range (1 + dimP D)).map (outI D)).flatMap (fun a => true :: ProperEqExtensive.encNat a) ++ [false]))

theorem prC_eq (Γ : EFG) : prC (dOf Γ) = ProperEqExtensive.encNat (1 + Γ.dim) ++ encCircuit (gen Γ) := by
  rw [gen_eq, prC, dimP_dOf]
  simp only [ProperEqExtensive.encList, List.flatMap_map, printG_eq, List.append_assoc]

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem encNat_pt' {f : α → ℕ} (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun x => ProperEqExtensive.encNat (f x)) e Turing.MultiTapeTM.encBits :=
  (ComputableInPolyTime.of_tidy nat_tp).comp (ComputableInPolyTime.unary_to_binary.comp hf)

@[fun_prop]
theorem encRat_pt' {f : α → ℚ} (hf : ComputableInPolyTime f e Encoding.encRat) :
    ComputableInPolyTime (fun x => CoupledMinMaxHardness.encRat (f x)) e Turing.MultiTapeTM.encBits :=
  CoupledMinMaxHardness.Codec.encRat_poly.comp hf

theorem printG_pt : ComputableInPolyTime printG EG Turing.MultiTapeTM.encBits := by
  unfold printG
  fun_prop

variable {D : α → DD} (hD : ComputableInPolyTime D e EDD)
include hD

@[fun_prop]
theorem CPl_pt' {i : α → ℕ} (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => CPl (PDof (D x) (i x))) e encUnary := by
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) e encUnary := ComputableInPolyTime.const 0
  have := playerGI_pt hD hi h0 h0 h0
  have he : (fun x => CPl (PDof (D x) (i x))) = fun x => (playerGI (PDof (D x) (i x)) 0 0 0).length :=
    funext fun x => CPl_eq _
  rw [he]
  exact (ComputableInPolyTime.length_list EG).comp this

@[fun_prop]
theorem baseP_pt' {dim i : α → ℕ} (hdim : ComputableInPolyTime dim e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => baseP (dim x) (PDof (D x)) (i x)) e encUnary := by
  simp only [baseP, sumR]
  fun_prop

theorem genGI_pt : ComputableInPolyTime (fun x => genGI (dimP (D x)) (nP (D x)) (PDof (D x))) e ELG := by
  have h1 := dimP_pt' hD
  have h2 := nP_pt' hD
  unfold genGI gC gIn
  fun_prop

@[fun_prop]
theorem own_pt' {p : α → ℕ} (hp : ComputableInPolyTime p e encUnary) :
    ComputableInPolyTime (fun x => own (D x) (p x)) e encUnary := by
  unfold own
  fun_prop

@[fun_prop]
theorem outJ_pt' {p j : α → ℕ} (hp : ComputableInPolyTime p e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => outJ (D x) (p x) (j x)) e encUnary := by
  have h1 := dimP_pt' hD
  have h2 := nP_pt' hD
  have h3 := OF_pt' hD hj (n := fun x => baseP (dimP (D x)) (PDof (D x)) (j x)) (by fun_prop)
    (j := fun x => p x - 1 - offP (D x) (j x)) (by fun_prop)
  unfold outJ
  fun_prop

theorem outs_pt : ComputableInPolyTime (fun x => (List.range (1 + dimP (D x))).map (outI (D x))) e EL := by
  have h1 := dimP_pt' hD
  show ComputableInPolyTime (fun x => (List.range (1 + dimP (D x))).map (fun p => outJ (D x) p (own (D x) p))) e EL
  fun_prop

theorem prC_pt' : ComputableInPolyTime (fun x => prC (D x)) e Turing.MultiTapeTM.encBits := by
  have h1 := dimP_pt' hD
  have hg := genGI_pt hD
  have ho := outs_pt hD
  have hp := printG_pt
  have a1 : ComputableInPolyTime (fun x => (genGI (dimP (D x)) (nP (D x)) (PDof (D x))).flatMap
      (fun g => true :: printG g)) e Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (enc := EG) (f := fun _ g => true :: printG g) hg
    have := hp.comp (ComputableInPolyTime.snd e EG)
    fun_prop
  have a2 : ComputableInPolyTime (fun x => ((List.range (1 + dimP (D x))).map (outI (D x))).flatMap
      (fun a => true :: ProperEqExtensive.encNat a)) e Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (f := fun _ a => true :: ProperEqExtensive.encNat a) ho
    have := ComputableInPolyTime.snd e encUnary
    fun_prop
  unfold prC
  fun_prop

end

end ProperEqExtensive.PPADRed.CP
end

section
namespace ProperEqExtensive.PPADRed.EPO
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec

section
variable {β : Type}

def tv (val : List Bool → β) (w : List Bool) : Bool × β := (w.headD false, val w.tail)
def tr (rest : List Bool → List Bool) (w : List Bool) : List Bool := if w.headD false then rest w.tail else w
def tl (val : List Bool → β) (rest : List Bool → List Bool) (w : List Bool) : List β × List Bool :=
  (((LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).1.filter (fun p => p.1)).map
    (fun p => p.2), (LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).2.tail)

theorem tl_iter1 {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[xs.length]
      (acc, xs.flatMap (fun a => true :: enc a) ++ r) = (acc ++ xs.map (fun a => (true, g a)), r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, LinearChoresCLS.Codec.pstep,
      tv, tr, List.headD_cons, List.tail_cons, if_true, hval, hrest]
    rw [ih]; simp

theorem tl_iter2 (val : List Bool → β) (rest : List Bool → List Bool) (n : ℕ)
    (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[n] (acc, false :: r) =
      (acc ++ List.replicate n (false, val r), false :: r) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [LinearChoresCLS.Codec.pstep, tv, tr, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false]
    rw [ih]; simp [List.replicate_succ]

theorem tl_spec {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (r : List Bool) :
    tl val rest (ProperEqExtensive.encList enc xs ++ r) = (xs.map g, r) := by
  have hw : ProperEqExtensive.encList enc xs ++ r = xs.flatMap (fun a => true :: enc a) ++ (false :: r) := by
    simp [ProperEqExtensive.encList]
  have hlen : xs.length ≤ (ProperEqExtensive.encList enc xs ++ r).length := by
    rw [hw, List.length_append]
    have : xs.length ≤ (xs.flatMap (fun a => true :: enc a)).length := by
      clear hw
      induction xs with
      | nil => simp
      | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    omega
  obtain ⟨n, hn⟩ : ∃ n, (ProperEqExtensive.encList enc xs ++ r).length = n + xs.length :=
    ⟨(ProperEqExtensive.encList enc xs ++ r).length - xs.length, by omega⟩
  unfold tl LinearChoresCLS.Codec.parseN
  rw [hn, Function.iterate_add_apply, hw, tl_iter1 val rest enc g hval hrest, tl_iter2]
  simp [List.filter_append, List.filter_map, Function.comp_def]

theorem tr_le (rest : List Bool → List Bool) (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (tr rest w).length ≤ w.length := by
  unfold tr
  cases w with
  | nil => simp
  | cons b w => cases b <;> simp; exact (h w).trans (by simp)

theorem tl_pt {encB : β ↪ List Bool} (val : List Bool → β) (rest : List Bool → List Bool)
    (hval : ComputableTidilyInPolyTime val Turing.MultiTapeTM.encBits encB)
    (hrest : ComputableTidilyInPolyTime rest Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (hshrink : ∀ w, (rest w).length ≤ w.length) :
    ComputableInPolyTime (tl val rest) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList encB) Turing.MultiTapeTM.encBits) := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  have htv : ComputableTidilyInPolyTime (tv val) Turing.MultiTapeTM.encBits (encPair encBool encB) :=
    hh.prod (hval.comp ComputableTidilyInPolyTime.bitsTail)
  have htr : ComputableTidilyInPolyTime (tr rest) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    unfold tr
    exact ComputableTidilyInPolyTime.cond hh (hrest.comp ComputableTidilyInPolyTime.bitsTail)
      ComputableTidilyInPolyTime.id'
  have hp := LinearChoresCLS.Codec.parseN_poly (tv val) (tr rest) htv htr (tr_le rest hshrink)
    (count := fun w : List Bool => w.length) (word := fun w => w)
    ComputableTidilyInPolyTime.length_bits ComputableTidilyInPolyTime.id'
  have hP : ComputableInPolyTime (fun w : List Bool =>
      LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w) Turing.MultiTapeTM.encBits
      (encPair (Turing.MultiTapeTM.encList (encPair encBool encB)) Turing.MultiTapeTM.encBits) :=
    .of_tidy hp
  unfold tl
  fun_prop

end

def optV (w : List Bool) : ℕ := if w.headD false then natV w.tail + 1 else 0
def optR (w : List Bool) : List Bool := if w.headD false then natR w.tail else w.tail
def optG : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

theorem optV_spec (o : Option ℕ) (r : List Bool) : optV (ProperEqExtensive.encOptNat o ++ r) = optG o := by
  cases o with
  | none => simp [optV, ProperEqExtensive.encOptNat, optG]
  | some n =>
    simp only [optV, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true, optG]
    rw [show natV (ProperEqExtensive.encNat n ++ r) = n from natV_spec n r]

theorem optR_spec (o : Option ℕ) (r : List Bool) : optR (ProperEqExtensive.encOptNat o ++ r) = r := by
  cases o with
  | none => simp [optR, ProperEqExtensive.encOptNat]
  | some n =>
    simp only [optR, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true]
    exact natR_spec n r

theorem optR_le (w : List Bool) : (optR w).length ≤ w.length := by
  unfold optR
  split_ifs
  · exact (natR_le _).trans (by simp)
  · simp

theorem optV_tidy : ComputableTidilyInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool => natV w.tail) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := .of_tidy (natV_tidy.comp ComputableTidilyInPolyTime.bitsTail)
  have : ComputableInPolyTime optV Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    unfold optV; fun_prop
  exact this.tidy

theorem optR_tidy : ComputableTidilyInPolyTime optR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hh : ComputableTidilyInPolyTime (fun w : List Bool => w.headD false)
      Turing.MultiTapeTM.encBits encBool := ComputableTidilyInPolyTime.headD (encA := encBool) false
  unfold optR
  exact ComputableTidilyInPolyTime.cond hh (natR_tidy.comp ComputableTidilyInPolyTime.bitsTail)
    ComputableTidilyInPolyTime.bitsTail

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive.PPADRed.EPO
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec

theorem pnatV (n : ℕ) (r : List Bool) : natV (ProperEqExtensive.encNat n ++ r) = n := natV_spec n r
theorem pnatR (n : ℕ) (r : List Bool) : natR (ProperEqExtensive.encNat n ++ r) = r := natR_spec n r

def skipT (w : List Bool) : List Bool :=
  (tl optV optR (tl natV natR (natR (natR (natR w)))).2).2

theorem skipT_spec (T : ProperEqExtensive.TFDP) (r : List Bool) : skipT (T.enc ++ r) = r := by
  simp only [skipT, ProperEqExtensive.TFDP.enc, List.append_assoc, pnatR,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec]

theorem iter_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (k : ℕ) (acc : List β) (w : List Bool) :
    ((LinearChoresCLS.Codec.pstep val rest)^[k] (acc, w)).2.length ≤ w.length := by
  induction k generalizing acc w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ _).trans (h w)

theorem tl_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (h : ∀ w, (rest w).length ≤ w.length) (w : List Bool) : (tl val rest w).2.length ≤ w.length := by
  unfold tl LinearChoresCLS.Codec.parseN
  simp only [List.length_tail]
  have := iter_le (tv val) (tr rest) (tr_le rest h) w.length [] w
  omega

theorem skipT_le (w : List Bool) : (skipT w).length ≤ w.length := by
  unfold skipT
  refine (tl_le _ _ optR_le _).trans ((tl_le _ _ natR_le _).trans ?_)
  exact (natR_le _).trans ((natR_le _).trans (natR_le _))

theorem flat_len_ge {α : Type} (e : α → List Bool) (L : List α) :
    L.length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem flat_len_mem {α : Type} (e : α → List Bool) (L : List α) (a : α) (ha : a ∈ L) :
    (e a).length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

theorem tm_le_enc (T : ProperEqExtensive.TFDP) : T.m ≤ T.enc.length := by
  have h := flat_len_ge ProperEqExtensive.encOptNat
    (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))
  simp only [List.length_ofFn] at h
  simp only [ProperEqExtensive.TFDP.enc, ProperEqExtensive.encList, List.length_append]
  omega

theorem m_le_enc (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) : (Γ.T i).m ≤ Γ.enc.length := by
  have h1 := tm_le_enc (Γ.T i)
  have h2 := flat_len_mem id (List.ofFn fun i => (Γ.T i).enc) (Γ.T i).enc
    (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [id] at h2
  simp only [ProperEqExtensive.EFG.enc, ProperEqExtensive.encList, List.length_append, id]
  omega

def pM (w : List Bool) : List ℕ := (tl natV skipT (natR w)).1

theorem encList_id_ofFn {n : ℕ} (f : Fin n → ProperEqExtensive.TFDP) :
    ProperEqExtensive.encList id (List.ofFn fun i => (f i).enc) =
      ProperEqExtensive.encList ProperEqExtensive.TFDP.enc (List.ofFn f) := by
  simp [ProperEqExtensive.encList, List.flatMap, List.map_ofFn, Function.comp_def]

theorem tm_val (T : ProperEqExtensive.TFDP) (r : List Bool) : natV (T.enc ++ r) = T.m := by
  simp only [ProperEqExtensive.TFDP.enc, List.append_assoc, pnatV]

theorem pM_spec (Γ : ProperEqExtensive.EFG) : pM Γ.enc = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [pM, ProperEqExtensive.EFG.enc, List.append_assoc, pnatR, encList_id_ofFn,
    tl_spec natV skipT ProperEqExtensive.TFDP.enc ProperEqExtensive.TFDP.m tm_val skipT_spec,
    List.map_ofFn]
  rfl

def msC (w : List Bool) : List ℕ := (pM w).map (fun m => min w.length m)

theorem msC_spec (Γ : ProperEqExtensive.EFG) : msC Γ.enc = List.ofFn (fun i => (Γ.T i).m) := by
  simp only [msC, pM_spec, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp]
  exact Nat.min_eq_right (m_le_enc Γ i)

theorem take_ofFn_sum {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    ((List.ofFn f).take i).sum = ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), f j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.sum_cons, ih (fun j => f j.succ) i]
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.val_succ]

theorem off_eq (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) :
    ((List.ofFn (fun j => (Γ.T j).m)).take i).sum = Γ.off i := by
  rw [take_ofFn_sum]
  simp only [ProperEqExtensive.EFG.off]
  rfl

theorem encRat_same : CoupledMinMaxHardness.encRat = ProperEqExtensive.encRat := by
  funext q; rfl

def qB (w : List Bool) : ℕ := 2 ^ ((w.length + 10) ^ 3)

def gq (q : ((List Bool × List ℚ) × ℕ) × ℕ) : ℚ :=
  ratRound (q.1.1.2.getD (((msC q.1.1.1).take q.1.2).sum + q.2) 0) (qB q.1.1.1)

def blk (p : List Bool × List ℚ) : List (List ℚ) :=
  (List.range (msC p.1).length).map (fun i =>
    (List.range ((msC p.1).getD i 0)).map (fun σ => gq ((p, i), σ)))

def prt (B : List (List ℚ)) : List Bool :=
  B.flatMap (fun b => true :: (b.flatMap (fun q => true :: CoupledMinMaxHardness.encRat q) ++ [false])) ++ [false]

def Oo (p : List Bool × List ℚ) : List Bool := prt (blk p)

theorem range_map_ofFn {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem <;> simp

theorem blk_spec (Γ : ProperEqExtensive.EFG) (l : List ℚ) :
    blk (Γ.enc, l) = List.ofFn (fun i : Fin Γ.n => List.ofFn (fun σ : Fin (Γ.T i).m =>
      Ext.extOut Γ l i σ)) := by
  simp only [blk, msC_spec, List.length_ofFn, range_map_ofFn]
  congr 1
  funext i
  have hg : (List.ofFn fun j => (Γ.T j).m).getD i 0 = (Γ.T i).m := by
    simp [List.getD_eq_getElem?_getD]
  rw [hg]
  congr 1
  funext σ
  simp only [gq, msC_spec, off_eq, Ext.extOut, qB, Ext.qBound]

theorem prt_ofFn {n : ℕ} (m : Fin n → ℕ) (g : ∀ i, Fin (m i) → ℚ) :
    prt (List.ofFn (fun i => List.ofFn (g i))) =
      ProperEqExtensive.encList id (List.ofFn fun i => ProperEqExtensive.encRatVec (g i)) := by
  simp only [prt, ProperEqExtensive.encList, ProperEqExtensive.encRatVec, encRat_same, id,
    List.flatMap, List.map_ofFn]
  congr 3
  funext i
  simp [Function.comp_def, List.map_ofFn]

theorem Oo_spec (Γ : ProperEqExtensive.EFG) (l : List ℚ) :
    Oo (Γ.enc, l) = Γ.encProfile (Ext.extOut Γ l) := by
  rw [Oo, blk_spec, prt_ofFn]
  rfl

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive.PPADRed.EPO
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec

abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat

theorem skipT_pt : ComputableTidilyInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have h1 := tl_pt natV natR natV_tidy natR_tidy natR_le
  have h2 := tl_pt optV optR optV_tidy optR_tidy optR_le
  have hr : ComputableInPolyTime natR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := .of_tidy natR_tidy
  have : ComputableInPolyTime skipT Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    have h3 := ComputableInPolyTime.snd' (h2.comp (ComputableInPolyTime.snd' (h1.comp (hr.comp (hr.comp hr)))))
    exact h3
  exact this.tidy

theorem pM_pt : ComputableInPolyTime pM Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
  have h1 := tl_pt natV skipT natV_tidy skipT_pt skipT_le
  have hr : ComputableInPolyTime natR Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := .of_tidy natR_tidy
  exact ComputableInPolyTime.fst' (h1.comp hr)

theorem msC_pt : ComputableInPolyTime msC Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList encUnary) := by
  have h := pM_pt
  unfold msC
  fun_prop

theorem qB_pt : ComputableInPolyTime qB Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun w : List Bool => (w.length + 10) ^ 3) Turing.MultiTapeTM.encBits encUnary := by
    fun_prop
  exact ComputableInPolyTime.binary_two_pow.comp h1

theorem sumU_pt : ComputableInPolyTime (fun L : List ℕ => L.sum) (Turing.MultiTapeTM.encList encUnary)
    Turing.MultiTapeTM.encNat := by
  have h1 : ComputableInPolyTime (fun L : List ℕ => L.map (fun n => n)) (Turing.MultiTapeTM.encList encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    fun_prop
  have h2 := (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp h1
  have he : (List.sum ∘ fun L : List ℕ => List.map (fun n => n) L) = fun L : List ℕ => L.sum := by
    funext L; simp
  rw [he] at h2
  exact h2

end ProperEqExtensive.PPADRed.EPO
end

section
namespace ProperEqExtensive.PPADRed.RP
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec

abbrev ELN : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat
abbrev EPN : ℕ × List ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair ELN ELN)
abbrev EQ : List ℚ ↪ List Bool := Turing.MultiTapeTM.encList Encoding.encRat
abbrev EL : List ℕ ↪ List Bool := Turing.MultiTapeTM.encList encUnary
abbrev PD := ℕ × List ℕ × List ℕ
abbrev TMr := List ℚ × List ℕ
abbrev Ctx := List PD × List TMr × List ℚ × ℕ
abbrev EPD : PD ↪ List Bool := encPair encUnary (encPair EL EL)
abbrev ETM : TMr ↪ List Bool := encPair EQ EL
abbrev ECtx : Ctx ↪ List Bool :=
  encPair (Turing.MultiTapeTM.encList EPD) (encPair (Turing.MultiTapeTM.encList ETM) (encPair EQ encUnary))

def vA (w : List Bool) : List Bool := natR (natR w)
def vP (w : List Bool) : List ℕ × List Bool := EPO.tl natV natR (natR (vA w))
def vD (w : List Bool) : List ℕ × List Bool := EPO.tl EPO.optV EPO.optR (vP w).2
def valT (w : List Bool) : ℕ × List ℕ × List ℕ := (natV (vA w), (vP w).1, (vD w).1)

def vQ (w : List Bool) : List ℚ × List Bool := EPO.tl ratV ratR w
def vS (w : List Bool) : List ℕ × List Bool := EPO.tl natV natR (vQ w).2
def valTm (w : List Bool) : List ℚ × List ℕ := ((vQ w).1, (vS w).1)
def skipTm (w : List Bool) : List Bool := (vS w).2

def pPl (w : List Bool) : List PD × List Bool := EPO.tl valT EPO.skipT (natR w)
def pTm (w : List Bool) : List TMr := (EPO.tl valTm skipTm (pPl w).2).1
def pZ (zw : List Bool) : List ℚ := (EPO.tl ratV ratR zw).1

def clipP (q : PD) : PD :=
  (min q.2.2.length q.1, q.2.1.map (fun p => min q.2.2.length p),
    q.2.2.map (fun o => min (q.2.1.length + 1) o))
def clipT (L : ℕ) (t : TMr) : TMr := (t.1, t.2.map (fun s => min L s))

def ctx (p : List Bool × List Bool) : Ctx :=
  ((pPl p.1).1.map clipP, (pTm p.1).map (clipT p.1.length), pZ p.2, (p.1.length + 10) ^ 6)

def tEnc (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : List Bool :=
  encRatVec t.pay ++ encList encNat (List.ofFn fun i => (t.seq i : ℕ))

def tImg (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : TMr := (List.ofFn t.pay, List.ofFn (fun l => (t.seq l : ℕ)))

def pdImg (T : TFDP) : PD :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => ALG.decN (T.dec σ)))

def CG (Γ : EFG) {N : ℕ} (z : Fin N → ℚ) : Ctx :=
  (List.ofFn (fun i => pdImg (Γ.T i)), Γ.terms.map (tImg Γ), List.ofFn z, (Γ.enc.length + 10) ^ 6)

theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r

theorem valT_spec (T : TFDP) (r : List Bool) : valT (T.enc ++ r) = pdImg T := by
  simp only [TFDP.enc, List.append_assoc, valT, vD, vP, vA, EPO.pnatR, EPO.pnatV,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR,
    EPO.tl_spec EPO.optV EPO.optR ProperEqExtensive.encOptNat EPO.optG EPO.optV_spec EPO.optR_spec,
    List.map_id, List.map_ofFn, pdImg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  congr 1
  funext σ
  simp only [Function.comp]
  cases T.dec σ <;> simp [EPO.optG, ALG.decN]

theorem tl_T_skip (T : TFDP) (r : List Bool) : EPO.skipT (T.enc ++ r) = r := EPO.skipT_spec T r

theorem valTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    valTm (tEnc Γ t ++ r) = tImg Γ t := by
  simp only [tEnc, encRatVec, List.append_assoc, valTm, vS, vQ,
    EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR, List.map_id, tImg]

theorem skipTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    skipTm (tEnc Γ t ++ r) = r := by
  simp only [tEnc, encRatVec, List.append_assoc, skipTm, vS, vQ,
    EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    EPO.tl_spec natV natR ProperEqExtensive.encNat id EPO.pnatV EPO.pnatR]

theorem pPl_spec (Γ : EFG) :
    pPl Γ.enc = (List.ofFn (fun i => pdImg (Γ.T i)), encList (tEnc Γ) Γ.terms) := by
  have h : Γ.enc = encNat Γ.n ++ (encList TFDP.enc (List.ofFn Γ.T) ++ encList (tEnc Γ) Γ.terms) := by
    rw [← EPO.encList_id_ofFn]; unfold EFG.enc; rw [List.append_assoc]; rfl
  rw [pPl, h, EPO.pnatR, EPO.tl_spec valT EPO.skipT TFDP.enc pdImg valT_spec tl_T_skip, List.map_ofFn]
  rfl

theorem pTm_spec (Γ : EFG) : pTm Γ.enc = Γ.terms.map (tImg Γ) := by
  rw [pTm, pPl_spec]
  have := EPO.tl_spec valTm skipTm (tEnc Γ) (tImg Γ) (valTm_spec Γ) (skipTm_spec Γ) Γ.terms []
  rw [List.append_nil] at this
  simp only [this]

theorem pZ_spec {N : ℕ} (z : Fin N → ℚ) : pZ (encRatVec z) = List.ofFn z := by
  have := EPO.tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR (List.ofFn z) []
  rw [List.append_nil] at this
  simp only [pZ, encRatVec, this, List.map_id]

theorem clipP_img (T : TFDP) : clipP (pdImg T) = pdImg T := by
  simp only [clipP, pdImg, List.length_ofFn, List.map_ofFn]
  refine Prod.ext (Nat.min_eq_right T.root.2.le) (Prod.ext ?_ ?_)
  · simp only
    congr 1; funext j
    exact Nat.min_eq_right (T.parent j).2.le
  · simp only
    congr 1; funext σ
    simp only [Function.comp]
    apply Nat.min_eq_right
    cases T.dec σ with
    | none => simp [ALG.decN]
    | some j => simp [ALG.decN]

theorem seq_le_enc (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (l : Fin Γ.n) : (t.seq l : ℕ) ≤ Γ.enc.length :=
  (t.seq l).2.le.trans (EPO.m_le_enc Γ l)

theorem clipT_img (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : clipT Γ.enc.length (tImg Γ t) = tImg Γ t := by
  simp only [clipT, tImg, List.map_ofFn]
  refine Prod.ext rfl ?_
  simp only
  congr 1; funext l
  simp only [Function.comp]
  exact Nat.min_eq_right (seq_le_enc Γ t l)

theorem ctx_spec (Γ : EFG) {N : ℕ} (z : Fin N → ℚ) : ctx (Γ.enc, encRatVec z) = CG Γ z := by
  simp only [ctx, pPl_spec, pTm_spec, pZ_spec, CG, List.map_ofFn, List.map_map]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only; congr 1; funext i; exact clipP_img _
  · simp only; congr 1; funext t; exact clipT_img Γ t

theorem vA_pt : ComputableInPolyTime vA Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  .of_tidy (by unfold vA; exact natR_tidy.comp natR_tidy)

theorem vP_pt : ComputableInPolyTime vP Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy |>.comp vA_pt)

theorem vD_pt : ComputableInPolyTime vD Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt EPO.optV EPO.optR EPO.optV_tidy EPO.optR_tidy EPO.optR_le
  exact h.comp (ComputableInPolyTime.snd' vP_pt)

theorem valT_pt : ComputableInPolyTime valT Turing.MultiTapeTM.encBits EPN := by
  have h1 := vP_pt
  have h2 := vD_pt
  have h5 : ComputableInPolyTime (fun w => natV (vA w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := (ComputableInPolyTime.of_tidy natV_tidy).comp vA_pt
  unfold valT
  exact h5.prod ((ComputableInPolyTime.fst' h1).prod (ComputableInPolyTime.fst' h2))

theorem vQ_pt : ComputableInPolyTime vQ Turing.MultiTapeTM.encBits
    (encPair EQ Turing.MultiTapeTM.encBits) :=
  EPO.tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le

theorem vS_pt : ComputableInPolyTime vS Turing.MultiTapeTM.encBits
    (encPair ELN Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt natV natR natV_tidy natR_tidy natR_le
  exact h.comp (ComputableInPolyTime.snd' vQ_pt)

theorem valTm_pt : ComputableInPolyTime valTm Turing.MultiTapeTM.encBits (encPair EQ ELN) :=
  (ComputableInPolyTime.fst' vQ_pt).prod (ComputableInPolyTime.fst' vS_pt)

theorem skipTm_pt : ComputableInPolyTime skipTm Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.snd' vS_pt

theorem skipTm_le (w : List Bool) : (skipTm w).length ≤ w.length := by
  unfold skipTm vS vQ
  exact (EPO.tl_le _ _ natR_le _).trans (EPO.tl_le _ _ ratR_le _)

theorem pPl_pt : ComputableInPolyTime pPl Turing.MultiTapeTM.encBits
    (encPair (Turing.MultiTapeTM.encList EPN) Turing.MultiTapeTM.encBits) := by
  have h := EPO.tl_pt valT EPO.skipT valT_pt.tidy EPO.skipT_pt EPO.skipT_le
  exact h.comp (ComputableInPolyTime.of_tidy natR_tidy)

theorem pTm_pt : ComputableInPolyTime pTm Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encList (encPair EQ ELN)) := by
  have h := EPO.tl_pt valTm skipTm valTm_pt.tidy skipTm_pt.tidy skipTm_le
  exact ComputableInPolyTime.fst' (h.comp (ComputableInPolyTime.snd' pPl_pt))

theorem pZ_pt : ComputableInPolyTime pZ Turing.MultiTapeTM.encBits EQ := by
  have h := EPO.tl_pt ratV ratR ratV_poly.tidy ratR_tidy ratR_le
  exact ComputableInPolyTime.fst' h

theorem clipP_pt : ComputableInPolyTime clipP EPN EPD := by
  unfold clipP
  fun_prop

theorem clipT_pt : ComputableInPolyTime (fun p : ℕ × (List ℚ × List ℕ) => clipT p.1 p.2)
    (encPair encUnary (encPair EQ ELN)) ETM := by
  unfold clipT
  fun_prop

theorem ctx_pt : ComputableInPolyTime ctx (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) ECtx := by
  have h1 := pPl_pt
  have h2 := pTm_pt
  have h3 := pZ_pt
  have h4 := clipP_pt
  have h5 := clipT_pt
  have a1 : ComputableInPolyTime (fun p : List Bool × List Bool => (pPl p.1).1.map clipP)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encList EPD) :=
    ComputableInPolyTime.mapWithInput (f := fun _ q => clipP q)
      (ComputableInPolyTime.fst' (h1.comp (ComputableInPolyTime.fst _ _)))
      (h4.comp (ComputableInPolyTime.snd _ _))
  have a2 : ComputableInPolyTime (fun p : List Bool × List Bool => (pTm p.1).map (clipT p.1.length))
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (Turing.MultiTapeTM.encList ETM) := by
    have hl : ComputableInPolyTime (fun q : (List Bool × List Bool) × (List ℚ × List ℕ) => q.1.1.length)
        (encPair (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) (encPair EQ ELN)) encUnary :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.mapWithInput (f := fun p q => clipT p.1.length q)
      (h2.comp (ComputableInPolyTime.fst _ _)) (h5.comp (hl.prod (ComputableInPolyTime.snd _ _)))
  have a3 : ComputableInPolyTime (fun p : List Bool × List Bool => (p.1.length + 10) ^ 6)
      (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) encUnary := by fun_prop
  unfold ctx
  exact a1.prod (a2.prod ((h3.comp (ComputableInPolyTime.snd _ _)).prod a3))

end ProperEqExtensive.PPADRed.RP
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.PPADRed.CP
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.ALG ALGP

def toData (q : ℕ × List ℕ × List ℕ) : ALG.Data := (q.1, q.2.1, q.2.2, List.replicate q.2.2.length 0)

def parseDD (w : List Bool) : DD :=
  (w.length, (RP.pPl w).1.map (fun q => toData (RP.clipP q)), (RP.pTm w).map (RP.clipT w.length))

theorem parseDD_spec (Γ : EFG) : parseDD Γ.enc = dOf Γ := by
  simp only [parseDD, dOf, RP.pPl_spec, RP.pTm_spec, List.map_ofFn, List.map_map]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only
    congr 1; funext i
    simp only [Function.comp]
    rw [RP.clipP_img]
    simp only [toData, dataOf, RP.pdImg, List.length_ofFn]
    congr 3
    apply List.ext_get <;> simp
  · simp only
    congr 1; funext t
    exact RP.clipT_img Γ t

theorem toData_pt : ComputableInPolyTime toData RP.EPD DE := by
  unfold toData
  fun_prop

theorem parseDD_pt : ComputableInPolyTime parseDD Turing.MultiTapeTM.encBits EDD := by
  have h1 := RP.pPl_pt
  have h2 := RP.pTm_pt
  have h4 := RP.clipP_pt
  have h5 := RP.clipT_pt
  have h6 := toData_pt
  have a1 : ComputableInPolyTime (fun w : List Bool => (RP.pPl w).1.map (fun q => toData (RP.clipP q)))
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList DE) :=
    ComputableInPolyTime.mapWithInput (f := fun _ q => toData (RP.clipP q))
      (ComputableInPolyTime.fst' h1) (h6.comp (h4.comp (ComputableInPolyTime.snd _ _)))
  have a2 : ComputableInPolyTime (fun w : List Bool => (RP.pTm w).map (RP.clipT w.length))
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encList ETm) := by
    have hl : ComputableInPolyTime (fun q : List Bool × (List ℚ × List ℕ) => q.1.length)
        (encPair Turing.MultiTapeTM.encBits (encPair RP.EQ RP.ELN)) encUnary :=
      (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits).comp (ComputableInPolyTime.fst _ _)
    have hf : ComputableInPolyTime (fun p : List Bool × (List ℚ × List ℕ) => RP.clipT p.1.length p.2)
        (encPair Turing.MultiTapeTM.encBits (encPair RP.EQ RP.ELN)) RP.ETM :=
      h5.comp (hl.prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.mapWithInput (f := fun w q => RP.clipT w.length q) h2 hf
  have a3 : ComputableInPolyTime (fun w : List Bool => w.length) Turing.MultiTapeTM.encBits encUnary :=
    ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits
  unfold parseDD
  exact a3.prod (a1.prod a2)

end ProperEqExtensive.PPADRed.CP
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProperEqExtensive.L54G.P
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG ALGP

theorem CPl4_eq (P : PE) : CPl4 P = (playerGI4 P 0 0 0 0 0).length := (playerGI4_len P 0 0 0 0 0).symm

def prC4 (D : DD) (b : Bool) : List Bool :=
  ProperEqExtensive.encNat (1 + dimP D) ++
    ((genGI4 (dimP D) (nP D) (PEof D b)).flatMap (fun g => true :: printG g) ++ [false]) ++
    (((List.range (dimP D)).map (outI4 D b)).flatMap (fun a => true :: ProperEqExtensive.encNat a) ++ [false])

theorem prC4_eq (Γ : EFG) (pl : Bool) : prC4 (dOf Γ) pl = encCircuit (genW Γ pl) := by
  rw [gen4_eq, prC4]
  simp only [ProperEqExtensive.encList, List.flatMap_map, printG_eq, List.append_assoc]

section
variable {α : Type} {e : α ↪ List Bool}
variable {D : α → DD} {b : α → Bool} (hD : ComputableInPolyTime D e EDD) (hb : ComputableInPolyTime b e encBool)
include hD hb

@[fun_prop]
theorem CPl4_pt' {i : α → ℕ} (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => CPl4 (PEof (D x) (b x) (i x))) e encUnary := by
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) e encUnary := ComputableInPolyTime.const 0
  have := playerGI4_pt hD hb hi h0 h0 h0 h0 h0
  have he : (fun x => CPl4 (PEof (D x) (b x) (i x))) =
      fun x => (playerGI4 (PEof (D x) (b x) (i x)) 0 0 0 0 0).length :=
    funext fun x => CPl4_eq _
  rw [he]
  exact (ComputableInPolyTime.length_list EG).comp this

@[fun_prop]
theorem baseP4_pt' {dim i : α → ℕ} (hdim : ComputableInPolyTime dim e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => baseP4 (dim x) (PEof (D x) (b x)) (i x)) e encUnary := by
  simp only [baseP4, sumR]
  fun_prop

@[fun_prop]
theorem playerGI4b_pt' {dim i : α → ℕ} (hdim : ComputableInPolyTime dim e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => playerGI4 (PEof (D x) (b x) (i x)) 0 (dim x + 2) 1 (dim x + 4)
      (baseP4 (dim x) (PEof (D x) (b x)) (i x))) e ELG := by
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) e encUnary := ComputableInPolyTime.const 0
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℕ)) e encUnary := ComputableInPolyTime.const 1
  have h2 : ComputableInPolyTime (fun x => dim x + 2) e encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun x => dim x + 4) e encUnary := by fun_prop
  have hB := baseP4_pt' hD hb hdim hi
  exact playerGI4_pt hD hb hi hB h0 h2 h1 h4

theorem genGI4_pt : ComputableInPolyTime (fun x => genGI4 (dimP (D x)) (nP (D x)) (PEof (D x) (b x))) e ELG := by
  have h1 := dimP_pt' hD
  have h2 := nP_pt' hD
  unfold genGI4 gC gIn gMul
  fun_prop

omit hb in
@[fun_prop]
theorem own4_pt' {p : α → ℕ} (hp : ComputableInPolyTime p e encUnary) :
    ComputableInPolyTime (fun x => own4 (D x) (p x)) e encUnary := by
  unfold own4
  fun_prop

@[fun_prop]
theorem outJ4_pt' {o j : α → ℕ} (ho : ComputableInPolyTime o e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => outJ4 (D x) (b x) (o x) (j x)) e encUnary := by
  have h1 := dimP_pt' hD
  have h2 := nP_pt' hD
  have hB := baseP4_pt' hD hb h1 hj
  have h3 := OF4_pt' hD hb hj hB (j := fun x => o x - offP (D x) (j x)) (by fun_prop)
  unfold outJ4
  fun_prop

theorem outs4_pt : ComputableInPolyTime (fun x => (List.range (dimP (D x))).map (outI4 (D x) (b x))) e CP.EL := by
  have h1 := dimP_pt' hD
  show ComputableInPolyTime (fun x => (List.range (dimP (D x))).map
    (fun o => outJ4 (D x) (b x) o (own4 (D x) (1 + o)))) e CP.EL
  fun_prop

theorem prC4_pt' : ComputableInPolyTime (fun x => prC4 (D x) (b x)) e Turing.MultiTapeTM.encBits := by
  have h1 := dimP_pt' hD
  have hg := genGI4_pt hD hb
  have ho := outs4_pt hD hb
  have hp := printG_pt
  have a1 : ComputableInPolyTime (fun x => (genGI4 (dimP (D x)) (nP (D x)) (PEof (D x) (b x))).flatMap
      (fun g => true :: printG g)) e Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (enc := EG) (f := fun _ g => true :: printG g) hg
    have := hp.comp (ComputableInPolyTime.snd e EG)
    fun_prop
  have a2 : ComputableInPolyTime (fun x => ((List.range (dimP (D x))).map (outI4 (D x) (b x))).flatMap
      (fun a => true :: ProperEqExtensive.encNat a)) e Turing.MultiTapeTM.encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (f := fun _ a => true :: ProperEqExtensive.encNat a) ho
    have := ComputableInPolyTime.snd e encUnary
    fun_prop
  unfold prC4
  fun_prop

end

end ProperEqExtensive.L54G.P
end

section
namespace ProperEqExtensive.L54G.Q
open Turing.MultiTapeTM
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG ALGP

section
variable (D : DD)

def canonB (p ρ τ : ℕ) : Bool :=
  (ancsP D p τ).all (fun τ' => decP D p τ' == 0 || anc (pd D p) ρ τ' ||
    ((actsP D p (decP D p τ' - 1)).all (fun b => !anc (pd D p) ρ b) &&
      τ' == a0P D p (decP D p τ' - 1)))

def momP (p σ τ : ℕ) : ℚ :=
  ((List.range (mP D p)).map (fun ρ => if canonB D p ρ σ && canonB D p ρ τ then (1 : ℚ) else 0)).sum

def all1 (i : ℕ) (t : List ℚ × List ℕ) : Bool :=
  (List.range (nP D)).all (fun l => l == i || refB D l (t.2.getD l 0))

def all2 (i j : ℕ) (t : List ℚ × List ℕ) : Bool :=
  (List.range (nP D)).all (fun l => l == i || l == j || refB D l (t.2.getD l 0))

def dTP (i : ℕ) : List (ℚ × List ℕ) :=
  D.2.2.map (fun t => (t.1.getD i 0, t.2)) ++
  D.2.2.map (fun t => (if all1 D i t then ((nP D : ℚ) - 2) * t.1.getD i 0 else 0,
    (List.range (nP D)).map (fun p => if p == i then t.2.getD i 0 else rootP D p))) ++
  D.2.2.flatMap (fun t => ((List.range (nP D)).filter (fun j => j != i)).map (fun j =>
    (if all2 D i j t then -(t.1.getD i 0) else 0,
     (List.range (nP D)).map (fun p => if p == j then t.2.getD j 0 else
       if p == i then t.2.getD i 0 else rootP D p))))

def pairV (a b : ℚ × List ℕ) : ℚ :=
  a.1 * b.1 * ((List.range (nP D)).map (fun p => momP D p (a.2.getD p 0) (b.2.getD p 0))).prod

def tsumP (i : ℕ) : ℚ :=
  ((dTP D i).flatMap (fun a => (dTP D i).map (fun b => pairV D a b))).sum

end

def testB (D : DD) : Bool :=
  (List.range (nP D)).all (fun i => decide (tsumP D i ≤ 0) && decide (0 ≤ tsumP D i))

abbrev EA : ℚ × List ℕ ↪ List Bool := encPair Encoding.encRat CP.EL

section
variable {α : Type} {e : α ↪ List Bool}

@[fun_prop]
theorem canonB_pt' {D : α → DD} {p ρ τ : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hp : ComputableInPolyTime p e encUnary) (hρ : ComputableInPolyTime ρ e encUnary)
    (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => canonB (D x) (p x) (ρ x) (τ x)) e encBool := by
  unfold canonB; fun_prop

@[fun_prop]
theorem momP_pt' {D : α → DD} {p σ τ : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hp : ComputableInPolyTime p e encUnary) (hσ : ComputableInPolyTime σ e encUnary)
    (hτ : ComputableInPolyTime τ e encUnary) :
    ComputableInPolyTime (fun x => momP (D x) (p x) (σ x) (τ x)) e Encoding.encRat := by
  unfold momP; fun_prop

@[fun_prop]
theorem all1_pt' {D : α → DD} {i : α → ℕ} {t : α → List ℚ × List ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (ht : ComputableInPolyTime t e ETm) :
    ComputableInPolyTime (fun x => all1 (D x) (i x) (t x)) e encBool := by
  unfold all1; fun_prop

@[fun_prop]
theorem all2_pt' {D : α → DD} {i j : α → ℕ} {t : α → List ℚ × List ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (ht : ComputableInPolyTime t e ETm) :
    ComputableInPolyTime (fun x => all2 (D x) (i x) (j x) (t x)) e encBool := by
  unfold all2; fun_prop

@[fun_prop]
theorem dTP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => dTP (D x) (i x)) e (Turing.MultiTapeTM.encList EA) := by
  unfold dTP; fun_prop

@[fun_prop]
theorem pairV_pt' {D : α → DD} {a b : α → ℚ × List ℕ} (hD : ComputableInPolyTime D e EDD)
    (ha : ComputableInPolyTime a e EA) (hb : ComputableInPolyTime b e EA) :
    ComputableInPolyTime (fun x => pairV (D x) (a x) (b x)) e Encoding.encRat := by
  unfold pairV; fun_prop

@[fun_prop]
theorem tsumP_pt' {D : α → DD} {i : α → ℕ} (hD : ComputableInPolyTime D e EDD)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => tsumP (D x) (i x)) e Encoding.encRat := by
  unfold tsumP; fun_prop

end

theorem testB_pt : ComputableInPolyTime testB EDD encBool := by
  unfold testB; fun_prop

end ProperEqExtensive.L54G.Q
end

section
namespace ProperEqExtensive.L54G.Q
open ProperEqExtensive ProperEqExtensive.PPADRed ProperEqExtensive.PPADRed.CP ProperEqExtensive.ALG

variable (Γ : EFG)

theorem mem_ancL_iff {T : TFDP} (τ σ : Fin T.m) : τ ∈ ancL T σ ↔ T.Anc τ σ := by
  simp [ancL]

theorem anc_dOf (p : Fin Γ.n) (ρ τ : Fin (Γ.T p).m) :
    anc (pd (dOf Γ) p) ρ τ = true ↔ (Γ.T p).Anc τ ρ := by
  rw [pd_dOf]; exact alg_anc (Γ.T p) (fun _ => 0) ρ τ

theorem canonB_spec (p : Fin Γ.n) (ρ τ : Fin (Γ.T p).m) :
    canon (Γ.T p) ρ τ = if canonB (dOf Γ) p ρ τ then 1 else 0 := by
  have key : (∀ τ' ∈ ancL (Γ.T p) τ, ∀ j, (Γ.T p).dec τ' = some j →
      (τ' ∈ ancL (Γ.T p) ρ ∨ ((∀ b ∈ actL (Γ.T p) j, b ∉ ancL (Γ.T p) ρ) ∧ τ' = act0 (Γ.T p) j))) ↔
      canonB (dOf Γ) p ρ τ = true := by
    rw [canonB, ← ancs_dOf, List.all_map, List.all_eq_true]
    apply forall_congr'; intro τ'
    apply imp_congr_right; intro _
    simp only [Function.comp_apply]
    have e1 := dec_dOf Γ p τ'
    cases hd : (Γ.T p).dec τ' with
    | none =>
      rw [hd] at e1; simp only [decN'] at e1
      simp [← e1]
    | some j =>
      rw [hd] at e1; simp only [decN'] at e1
      rw [← e1, Nat.add_sub_cancel, ← acts_dOf, ← a0_dOf, List.all_map]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Nat.add_one_ne_zero, false_or, List.all_eq_true, Function.comp_apply,
        Bool.not_eq_true', anc_dOf, mem_ancL_iff, Fin.val_inj]
      constructor
      · intro h
        rcases h j rfl with h1 | ⟨h1, h2⟩
        · left; exact h1
        · right; refine ⟨fun b hb => ?_, h2⟩
          have := h1 b hb
          cases hh : anc (pd (dOf Γ) ↑p) ↑ρ ↑b
          · rfl
          · exact absurd ((anc_dOf Γ p ρ b).1 hh) this
      · intro h j' hj'
        cases hj'
        rcases h with h1 | ⟨h1, h2⟩
        · left; exact h1
        · right; refine ⟨fun b hb hA => ?_, h2⟩
          have := h1 b hb
          rw [(anc_dOf Γ p ρ b).2 hA] at this
          exact Bool.noConfusion this
  rw [canon]
  by_cases h : canonB (dOf Γ) p ρ τ = true
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

theorem momP_spec (p : Fin Γ.n) (σ τ : Fin (Γ.T p).m) :
    momP (dOf Γ) p σ τ = mom (Γ.T p) σ τ := by
  rw [momP, mom, mP_dOf, ← finRange_map_val, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ρ _
  simp only [Function.comp_apply, canonB_spec]
  cases canonB (dOf Γ) p ρ σ <;> cases canonB (dOf Γ) p ρ τ <;> simp

def φ (a : ℚ × (∀ p : Fin Γ.n, Fin (Γ.T p).m)) : ℚ × List ℕ :=
  (a.1, List.ofFn (fun p => (a.2 p).val))

theorem getD_ofFn {n : ℕ} (g : Fin n → ℕ) (p : Fin n) : (List.ofFn g).getD p 0 = g p := by
  simp [List.getD_eq_getElem?_getD]

theorem range_map_ofFn {n : ℕ} (h : ℕ → ℕ) (g : Fin n → ℕ) (hg : ∀ p : Fin n, h p = g p) :
    (List.range n).map h = List.ofFn g := by
  rw [← finRange_map_val, List.map_map, List.ofFn_eq_map]
  apply List.map_congr_left
  intro p _; exact hg p

theorem dTP_spec (i : Fin Γ.n) : dTP (dOf Γ) i = (dTerms Γ i).map (φ Γ) := by
  rw [dTP, dTerms, show (dOf Γ).2.2 = Γ.terms.map (tD Γ) from rfl]
  simp only [List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, φ, tD_pay]
      rfl
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, φ]
      congr 1
      · rw [prod_ref1, all1, nP_dOf, tD_pay]
        split_ifs <;> simp
      · rw [nP_dOf]
        apply range_map_ofFn
        intro p
        by_cases hp : p = i
        · subst hp; simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]; exact tD_seq Γ t _
        · have : (p.val == i.val) = false := by simp [Fin.val_inj, hp]
          simp [this, Function.update_of_ne hp, rootSeq, rootP_dOf]
  · apply List.flatMap_congr
    intro t _
    rw [nP_dOf, ← map_val_filter Γ.n (fun j => decide (j ≠ i)) (fun j => j != i.val)
      (by intro j; by_cases h : j = i <;> simp [h, Fin.val_ne_iff, bne_iff_ne]), List.map_map]
    apply List.map_congr_left
    intro j hj
    have hji : j ≠ i := by simpa using (List.mem_filter.1 hj).2
    simp only [Function.comp_apply, φ]
    congr 1
    · rw [prod_ref2, all2, nP_dOf, tD_pay]
      split_ifs <;> simp
    · apply range_map_ofFn
      intro p
      by_cases hpj : p = j
      · subst hpj; simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]; exact tD_seq Γ t _
      · have h1 : (p.val == j.val) = false := by simp [Fin.val_inj, hpj]
        by_cases hpi : p = i
        · subst hpi; simp only [h1, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Function.update_of_ne hpj, Function.update_self]; exact tD_seq Γ t _
        · have h2 : (p.val == i.val) = false := by simp [Fin.val_inj, hpi]
          simp [h1, h2, Function.update_of_ne hpj, Function.update_of_ne hpi, rootSeq, rootP_dOf]

theorem tsumP_spec (i : Fin Γ.n) : tsumP (dOf Γ) i = testSum Γ i := by
  rw [tsumP, testSum, dTP_spec, List.flatMap_map]
  simp only [List.map_map]
  congr 1
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, pairV, φ, nP_dOf]
  congr 1
  rw [← finRange_map_val, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro p _
  simp only [Function.comp_apply, getD_ofFn, momP_spec]

theorem testB_spec : testB (dOf Γ) = polyTest Γ := by
  rw [testB, polyTest, Bool.eq_iff_iff, nP_dOf, all_range_iff, decide_eq_true_iff]
  apply forall_congr'; intro i
  simp only [Bool.and_eq_true, decide_eq_true_eq, tsumP_spec]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end ProperEqExtensive.L54G.Q
end

section
namespace ProperEqExtensive.L54G.Q
open Turing.MultiTapeTM ProperEqExtensive ProperEqExtensive.PPADRed

def testI (D : CP.DD) : Bool := testB D

theorem testI_spec (Γ : EFG) : testI (CP.dOf Γ) = polyTest Γ := testB_spec Γ

theorem testI_pt : ComputableInPolyTime testI CP.EDD encBool := testB_pt

end ProperEqExtensive.L54G.Q
end


