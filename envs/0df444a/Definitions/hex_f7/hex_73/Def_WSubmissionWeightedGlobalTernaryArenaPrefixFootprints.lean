-- Prove2me | Definitions.hex_f7.hex_73.Def_WSubmissionWeightedGlobalTernaryArenaPrefixFootprints
-- name    : WSubmissionWeightedGlobalTernaryArenaPrefixFootprints
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:48:38.588977+00:00
-- url     : https://prove2.me/theorems/f773fb90-f42c-5d46-923d-0c2f1c88abe0
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrefixFootprints
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_0b.hex_bb.Def_WSubmissionWeightedGlobalTernaryArenaPairMass
import Definitions.hex_56.hex_ea.Def_WSubmissionWeightedGlobalLightTernaryDimensionsBudget
import Definitions.hex_b2.hex_fa.Def_WSubmissionThreeSumLightTernaryInitialBudgets
import Definitions.hex_7d.hex_a1.Def_WSubmissionWeightedGlobalTernaryMomentWeightBounds
import Definitions.hex_0d.hex_34.Def_WSubmissionWeightedGlobalTernaryArenaCapacity
import Definitions.hex_98.hex_da.Def_WSubmissionThreeSumLightTernaryPairedPotential
import Definitions.hex_ed.hex_8d.Def_WSubmissionWeightedGlobalTernaryMomentChannelResources
import Definitions.hex_2c.hex_bc.Def_WSubmissionThreeSumLightTernaryAppendKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- Pointwise polynomial growth, uniformly over every executed prefix. -/
def Uniform (M : ℕ) (f : ℕ→ℕ→ℕ→ℕ) : Prop :=
  ∃ D E : ℕ, ∀ n U j, j≤Nat.clog M (n^2) → f n U j≤D*(n+U+1)^E

theorem Uniform.const (M c : ℕ) : Uniform M (fun _ _ _=>c) :=
  ⟨c,0,by simp⟩
theorem Uniform.add {M : ℕ} {f g : ℕ→ℕ→ℕ→ℕ}
    (hf : Uniform M f) (hg : Uniform M g) : Uniform M (fun n U j=>f n U j+g n U j) := by
  obtain ⟨D,E,hf⟩:=hf
  obtain ⟨D',E',hg⟩:=hg
  refine ⟨D+D',max E E',fun n U j hj=>?_⟩
  have hp : 1≤n+U+1 := by omega
  have h1 := (hf n U j hj).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hp (le_max_left E E')))
  have h2 := (hg n U j hj).trans (Nat.mul_le_mul_left D' (Nat.pow_le_pow_right hp (le_max_right E E')))
  change f n U j+g n U j≤_
  rw [add_mul]
  omega

theorem Uniform.mul {M : ℕ} {f g : ℕ→ℕ→ℕ→ℕ}
    (hf : Uniform M f) (hg : Uniform M g) : Uniform M (fun n U j=>f n U j*g n U j) := by
  obtain ⟨D,E,hf⟩:=hf
  obtain ⟨D',E',hg⟩:=hg
  refine ⟨D*D',E+E',fun n U j hj=>?_⟩
  simpa [pow_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul (hf n U j hj) (hg n U j hj)

theorem Uniform.pow {M : ℕ} {f : ℕ→ℕ→ℕ→ℕ} (hf : Uniform M f) (k : ℕ) :
    Uniform M (fun n U j=>(f n U j)^k) := by
  obtain ⟨D,E,hf⟩:=hf
  refine ⟨D^k,E*k,fun n U j hj=>?_⟩
  simpa [mul_pow,←pow_mul] using Nat.pow_le_pow_left (hf n U j hj) k

theorem Uniform.succ {M : ℕ} {f : ℕ→ℕ→ℕ→ℕ} (hf : Uniform M f) :
    Uniform M (fun n U j=>Nat.succ (f n U j)) :=
  hf.add (Uniform.const M 1)

theorem Uniform.mono {M : ℕ} {f g : ℕ→ℕ→ℕ→ℕ}
    (hg : Uniform M g) (h : ∀ n U j, j≤Nat.clog M (n^2) → f n U j≤g n U j) : Uniform M f := by
  obtain ⟨D,E,hg⟩:=hg
  exact ⟨D,E,fun n U j hj=>(h n U j hj).trans (hg n U j hj)⟩

theorem inputN (M : ℕ) : Uniform M (fun n _ _=>n) := ⟨1,1,by intros; simp; omega⟩
theorem inputU (M : ℕ) : Uniform M (fun _ U _=>U) := ⟨1,1,by intros; simp; omega⟩
theorem prefixCount {M : ℕ} (hM : 1<M) : Uniform M (fun _ _ j=>j) := by
  refine (inputN M |>.pow 2).mono ?_
  intro n U j hj
  exact hj.trans (LightWeightedGlobalDimensions.r_le hM n)

theorem digits {M b : ℕ} (hM : 1<M) (hb : 1<b) :
    Uniform M (fun n U _=>LightWeightedGlobalDimensions.J M b n U) := by
  refine (((inputN M |>.pow 2).add ((Uniform.const M 4).mul (inputU M))).add (Uniform.const M 3)).mono ?_
  intro n U j hj
  exact LightWeightedGlobalDimensions.J_le hM hb n U

theorem alphabet {M : ℕ} (hM : 1<M) (A : ℕ) : Uniform M (fun _ _ j=>A^j) := by
  refine ⟨M^(A+1),2*(A+1),fun n U j hj=>?_⟩
  have hh := (Nat.pow_le_pow_left (Nat.le_succ A) j).trans
    ((Nat.pow_le_pow_right (by omega : 1≤A+1) hj).trans (fixed_pow_clog M (A+1) n hM))
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+1≤n+U+1) _))

theorem alphabet_final {M : ℕ} (hM : 1<M) (A : ℕ) :
    Uniform M (fun n _ _=>A^(Nat.clog M (n^2))) := by
  obtain ⟨D,E,h⟩ := alphabet hM A
  exact ⟨D,E,fun n U j _=>h n U _ le_rfl⟩

theorem carries {M b : ℕ} (hM : 1<M) (hb : 1<b) :
    Uniform M (fun n U _=>2^(LightWeightedGlobalDimensions.J M b n U)) := by
  have hdigit : Uniform M (fun _ U _=>2^(Nat.clog b (4*U+1))) := by
    refine (((Uniform.const M b).mul (((Uniform.const M 4).mul (inputU M)).add (Uniform.const M 1)))).mono ?_
    intro n U j hj
    exact (Nat.pow_le_pow_left (by omega : 2≤b) _).trans
      (clog_power_bound hb (by omega : 0<4*U+1))
  have hfull := (hdigit.mul (alphabet_final hM 2)).mul (Uniform.const M 2)
  convert hfull using 1
  funext n U j
  simp [LightWeightedGlobalDimensions.J,LightWeightedGlobalDimensions.r,paddedLength,digitLength,pow_add,pow_succ]

/-- All fixed-degree scoring and reporting channels use this common cap. -/
def weight (H wordRadix U : ℕ) : ℕ :=
  WeightedGlobalMomentWeightBounds.leftBound U (2*H)+(2*wordRadix+1)^2

def sourceWidth {p m F : ℕ} [Fact p.Prime] (maps : Fin F→Weight m p) (cap : ℕ) : ℕ :=
  (localRecords maps cap false).length+(localRecords maps cap true).length+1

def wantedWidth {p m F : ℕ} [Fact p.Prime] (maps : Fin F→Weight m p) (τ : ℕ) : ℕ :=
  (WeightedGlobalGoodOutputCatalog.raws maps τ).length+F*WeightedGlobalGoodOutputCatalog.cap m p τ+1

/-- Every scalar in this record is a literal, positive arithmetic upper
bound for one of the actual source, count, tensor, span or budget kernels. -/
structure Numbers where
  localSize : ℕ
  radixCells : ℕ
  joinCells : ℕ
  hits : ℕ
  sourceHistogram : ℕ
  sourceWord : ℕ
  prefixCells : ℕ
  bankCells : ℕ
  nearMetadata : ℕ
  nearDivision : ℕ
  frontendWord : ℕ
  tensorCells : ℕ
  tensorWord : ℕ
  potentialWord : ℕ
  spanCells : ℕ
  originalMatrixCells : ℕ
  menuCells : ℕ
  budgets : ℕ
  depth : ℕ
  reporterWord : ℕ
  reporterCells : ℕ
  candidateScore : ℕ
  prefixHeader : ℕ

def Numbers.list (A : Numbers) : List ℕ :=
  [A.localSize,A.radixCells,A.joinCells,A.hits,A.sourceHistogram,A.sourceWord,
   A.prefixCells,A.bankCells,A.nearMetadata,A.nearDivision,A.frontendWord,
   A.tensorCells,A.tensorWord,A.potentialWord,A.spanCells,A.originalMatrixCells,
   A.menuCells,A.budgets,A.depth,A.reporterWord,A.reporterCells,A.candidateScore,A.prefixHeader]

def Fits (C : ℕ) (A : Numbers) : Prop := ∀v∈A.list, v≤C

theorem Fits.localSize {C : ℕ} {A : Numbers} (h : Fits C A) : A.localSize≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.radixCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.radixCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.joinCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.joinCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.hits {C : ℕ} {A : Numbers} (h : Fits C A) : A.hits≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.sourceHistogram {C : ℕ} {A : Numbers} (h : Fits C A) : A.sourceHistogram≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.sourceWord {C : ℕ} {A : Numbers} (h : Fits C A) : A.sourceWord≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.prefixCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.prefixCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.bankCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.bankCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.nearMetadata {C : ℕ} {A : Numbers} (h : Fits C A) : A.nearMetadata≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.nearDivision {C : ℕ} {A : Numbers} (h : Fits C A) : A.nearDivision≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.frontendWord {C : ℕ} {A : Numbers} (h : Fits C A) : A.frontendWord≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.tensorCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.tensorCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.tensorWord {C : ℕ} {A : Numbers} (h : Fits C A) : A.tensorWord≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.potentialWord {C : ℕ} {A : Numbers} (h : Fits C A) : A.potentialWord≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.spanCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.spanCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.originalMatrixCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.originalMatrixCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.menuCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.menuCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.budgets {C : ℕ} {A : Numbers} (h : Fits C A) : A.budgets≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.depth {C : ℕ} {A : Numbers} (h : Fits C A) : A.depth≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.reporterWord {C : ℕ} {A : Numbers} (h : Fits C A) : A.reporterWord≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.reporterCells {C : ℕ} {A : Numbers} (h : Fits C A) : A.reporterCells≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.candidateScore {C : ℕ} {A : Numbers} (h : Fits C A) : A.candidateScore≤C :=
  h _ (by simp [Numbers.list])

theorem Fits.prefixHeader {C : ℕ} {A : Numbers} (h : Fits C A) : A.prefixHeader≤C :=
  h _ (by simp [Numbers.list])

theorem Numbers.sum_list (A : Numbers) : A.list.sum=A.localSize+(A.radixCells+(A.joinCells+(A.hits+(A.sourceHistogram+(A.sourceWord+(A.prefixCells+(A.bankCells+(A.nearMetadata+(A.nearDivision+(A.frontendWord+(A.tensorCells+(A.tensorWord+(A.potentialWord+(A.spanCells+(A.originalMatrixCells+(A.menuCells+(A.budgets+(A.depth+(A.reporterWord+(A.reporterCells+(A.candidateScore+(A.prefixHeader+0)))))))))))))))))))))) := by
  simp only [Numbers.list,List.sum_cons,List.sum_nil]

def numbers {p m F : ℕ} [Fact p.Prime] (maps : Fin F→Weight m p)
    (τ cap M b K H drift scale n U j : ℕ) : Numbers :=
  let J := LightWeightedGlobalDimensions.J M b n U
  let N := fixedLength m*j
  let W := sourceWidth maps cap
  let Z := wantedWidth maps τ
  let R := 4^fixedLength m
  let Q := R^j
  let P := p*(p+1)^j
  let A := (2^(fixedAlpha m 2))^j
  let G := F^j
  let weights := weight H (4^fixedLength m) U
  let hits := n*W^j
  let count := n*2^J*Z^j
  let sourceV := A*weights*(2*hits+1)
  let eulerV := 2*(N+1)*Q*sourceV
  let tensorV := Q^2*n^2*(W^j)^2*weights^2
  let Λ := J+2
  let width := TernaryPairedColumnEnumeration.width K
  let poly := (LightTernaryPairedPolynomial.polynomial K).coefficient.toNat*
    (tensorV+1)^(LightTernaryPairedPolynomial.polynomial K).degree
  { localSize := W+Z+106
    radixCells := (j+1)*(W^j+1)
    joinCells := 10+n+2*W^j+4*p^j+P+2*hits
    hits := hits
    sourceHistogram := G*Q+1
    sourceWord := p+p*p*(p+1)^j+p+1+
      R+R*R*(R+1)^j+R+1+F+F*F*(F+1)^j+F+1+
      4*P+12*p^j+32+3*Q+16+G*Q+1+A+A*hits*weights+(hits+1)*weights+
      (2*R)^j+(2*F)^j+
      3*LightTernaryAppendKeys.word (J+2) p p (p^j)+
      p^j+J+16+p+R+F+Z+(8*P+4*p+16)+(2*R)^j+(2*F)^j+n+j+
      2*(n*n+n+p^j*p+16)
    prefixCells := Q+2*N+9+208583773991487092479797000000000000000000000+3413539902549447179746664*N+j+m+F+(F+1)*(F+1)^j+4*Q+3413539902549447179746924
    bankCells := G*(N+1)*Q+4*Q+2*N+1
    nearMetadata := 2*N*Q+N
    nearDivision := eulerV+3
    frontendWord := 3413539902549447179756664*(N+Q+G+count+Q+(N+1)*Q+2*Q+4*Q+Q*sourceV+
      eulerV+(Q*sourceV)^2+Q*(Q*sourceV)^2+100)
    tensorCells := count*Λ^4+width+5
    tensorWord := (2*R+2)^2+Λ+count+Λ^4+4*(Λ^4+Λ^5+Λ+8)
    potentialWord := 10*(Λ^(width+1)+Λ^width+width+Λ+2)+
      2*(Λ^width+1)*(poly+1)+poly+count*Λ^width*poly
    spanCells := p^j*J
    originalMatrixCells := n*2^J*(J+2)
    menuCells := (8*p^(4*K+1)*(J+3))^2*(J+2)
    budgets := (p^(2*K))^j+(drift*scale)^j*
      LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n J (n*2^J)+9^j*n^2
    depth := n+5*N+j+J+100
    reporterWord := WeightedGlobalMomentDetectorResources.coefficient
        (WeightedGlobalArenaPairMass.envelope maps cap M n) H*
          (U+1)^WeightedGlobalMomentDetectorResources.degree H+
      (WeightedGlobalMomentChannelResources.need (WeightedGlobalArenaPairMass.envelope maps cap M n) U (2*H)).word+
      2*n+2^(2*N+1)+16+(n*n+n+p^j+16)+2*U+3
    reporterCells := (2*H+1)*(count+1)+3*count+4*n+2+(2*N+1)
    candidateScore := n^2+(2^(fixedPi m 2*K))^j*count*((n*W^j)^2)^K*
      Λ^(2*K)*(((2*K).factorial*(2*R+1)^(2*K))^2)
    prefixHeader := 106+100*(j+m+p+p^j+fixedAlpha m 2+WeightedGlobalArenaSourceSetup.alphaRank m+2*R+J+
      N+208583773991487092479797000000000000000000000*m*j+2*N+F^j+Q+p^j*p+fixedAlpha m 2*j+A+WeightedGlobalArenaSourceSetup.alphaRank m*j+
      (N+1)*Q+N*Q+(3411048638174217874777508*(WeightedGlobalArenaSourceSetup.alphaRank m*j)+7473793125687914907468*(fixedAlpha m 2*j))+(R+1)^j+(p^(2*K))^j*p^(2*K)+
      9^j*n^2*9+
      LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n J (n*2^J)*
        (drift*scale)^j*drift*scale+
      LightTernaryInitialBudgets.word K b (p^(2*K)) drift scale n J (n*2^J)*
        (drift*scale)^j*drift+9) }

def total {p m F : ℕ} [Fact p.Prime] (maps : Fin F→Weight m p)
    (τ cap M b K H drift scale n U j : ℕ) : ℕ :=
  (numbers maps τ cap M b K H drift scale n U j).list.sum

attribute [irreducible] Uniform


/-- The bound is uniform in the actual original magnitude and all prefixes;
all alphabets and circuit degrees are fixed by the compiled program. -/
theorem numbers_uniform {p m F M b : ℕ} [Fact p.Prime]
    (maps : Fin F→Weight m p) (τ cap K H drift scale : ℕ)
    (hM : 1<M) (hb : 1<b) :
    Uniform M (total maps τ cap M b K H drift scale) := by
  have hn := inputN M
  have hU := inputU M
  have hj := prefixCount hM
  have hJ := digits hM hb
  have hcarry := carries hM hb
  have hpow (A : ℕ) := alphabet hM A
  have hN : Uniform M (fun _ _ j=>fixedLength m*j) := (Uniform.const M _).mul hj
  have hW : Uniform M (fun _ _ j=>(sourceWidth maps cap)^j) := hpow _
  have hZ : Uniform M (fun _ _ j=>(wantedWidth maps τ)^j) := hpow _
  have hQ : Uniform M (fun _ _ j=>(4^fixedLength m)^j) := hpow _
  have hP : Uniform M (fun _ _ j=>(p+1)^j) := hpow _
  have hFp : Uniform M (fun _ _ j=>F^j) := hpow _
  have hF : Uniform M (fun _ _ j=>(F+1)^j) := hpow _
  have hR : Uniform M (fun _ _ j=>(4^fixedLength m+1)^j) := hpow _
  have hp : Uniform M (fun _ _ j=>p^j) := hpow _
  have hA : Uniform M (fun _ _ j=>(2^fixedAlpha m 2)^j) := hpow _
  have hB : Uniform M (fun _ _ j=>(p^(2*K))^j) := hpow _
  have hD : Uniform M (fun _ _ j=>(drift*scale)^j) := hpow _
  have h2R : Uniform M (fun _ _ j=>(2*(4^fixedLength m))^j) := hpow _
  have h2F : Uniform M (fun _ _ j=>(2*F)^j) := hpow _
  have hscale : Uniform M (fun _ _ j=>(2^(fixedPi m 2*K))^j) := hpow _
  have h9 : Uniform M (fun _ _ j=>9^j) := hpow _
  have field0 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).localSize) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.const M (sourceWidth maps cap + wantedWidth maps τ + 106)
  have field1 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).radixCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul (Uniform.add hj (Uniform.const M 1)) (Uniform.add hW (Uniform.const M 1))
  have field2 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).joinCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.const M 10) hn) (Uniform.mul (Uniform.const M 2) hW)) (Uniform.mul (Uniform.const M 4) hp)) (Uniform.mul (Uniform.const M p) hP)) (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW))
  have field3 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).hits) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul hn hW
  have field4 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).sourceHistogram) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.mul hFp hQ) (Uniform.const M 1)
  have field5 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).sourceWord) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.const M p) (Uniform.mul (Uniform.const M (p * p)) hP)) (Uniform.const M p)) (Uniform.const M 1)) (Uniform.const M (4 ^ fixedLength m))) (Uniform.mul (Uniform.const M (4 ^ fixedLength m * 4 ^ fixedLength m)) hR)) (Uniform.const M (4 ^ fixedLength m))) (Uniform.const M 1)) (Uniform.const M F)) (Uniform.mul (Uniform.const M (F * F)) hF)) (Uniform.const M F)) (Uniform.const M 1)) (Uniform.mul (Uniform.const M 4) (Uniform.mul (Uniform.const M p) hP))) (Uniform.mul (Uniform.const M 12) hp)) (Uniform.const M 32)) (Uniform.mul (Uniform.const M 3) hQ)) (Uniform.const M 16)) (Uniform.mul hFp hQ)) (Uniform.const M 1)) hA) (Uniform.mul (Uniform.mul hA (Uniform.mul hn hW)) (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2))))) (Uniform.mul (Uniform.add (Uniform.mul hn hW) (Uniform.const M 1)) (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2))))) h2R) h2F) (Uniform.mul (Uniform.const M 3) (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M 20) (Uniform.add (Uniform.add (Uniform.mul (Uniform.mul (Uniform.add (Uniform.add hJ (Uniform.const M 2)) (Uniform.const M 1)) (Uniform.const M (p + 1))) (Uniform.const M (p + p + 1))) (Uniform.const M p)) (Uniform.const M 10))) (Uniform.const M 100)) (Uniform.mul hp (Uniform.const M p))) (Uniform.const M 100)))) hp) hJ) (Uniform.const M 16)) (Uniform.const M p)) (Uniform.const M (4 ^ fixedLength m))) (Uniform.const M F)) (Uniform.const M (wantedWidth maps τ))) (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M 8) (Uniform.mul (Uniform.const M p) hP)) (Uniform.const M (4 * p))) (Uniform.const M 16))) h2R) h2F) hn) hj) (Uniform.mul (Uniform.const M 2) (Uniform.add (Uniform.add (Uniform.add (Uniform.mul hn hn) hn) (Uniform.mul hp (Uniform.const M p))) (Uniform.const M 16)))
  have field6 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).prefixCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add hQ (Uniform.mul (Uniform.const M 2) (Uniform.mul (Uniform.const M (fixedLength m)) hj))) (Uniform.const M 9)) (Uniform.const M 208583773991487092479797000000000000000000000)) (Uniform.mul (Uniform.const M 3413539902549447179746664) (Uniform.mul (Uniform.const M (fixedLength m)) hj))) hj) (Uniform.const M m)) (Uniform.const M F)) (Uniform.mul (Uniform.const M (F + 1)) hF)) (Uniform.mul (Uniform.const M 4) hQ)) (Uniform.const M 3413539902549447179746924)
  have field7 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).bankCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.mul hFp (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) (Uniform.const M 1))) hQ) (Uniform.mul (Uniform.const M 4) hQ)) (Uniform.mul (Uniform.const M 2) (Uniform.mul (Uniform.const M (fixedLength m)) hj))) (Uniform.const M 1)
  have field8 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).nearMetadata) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.mul (Uniform.mul (Uniform.const M 2) (Uniform.mul (Uniform.const M (fixedLength m)) hj)) hQ) (Uniform.mul (Uniform.const M (fixedLength m)) hj)
  have field9 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).nearDivision) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.const M 2) (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) (Uniform.const M 1))) hQ) (Uniform.mul (Uniform.mul hA (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2)))) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW)) (Uniform.const M 1)))) (Uniform.const M 3)
  have field10 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).frontendWord) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul (Uniform.const M 3413539902549447179756664) (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) hQ) hFp) (Uniform.mul (Uniform.mul hn hcarry) hZ)) hQ) (Uniform.mul (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) (Uniform.const M 1)) hQ)) (Uniform.mul (Uniform.const M 2) hQ)) (Uniform.mul (Uniform.const M 4) hQ)) (Uniform.mul hQ (Uniform.mul (Uniform.mul hA (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2)))) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW)) (Uniform.const M 1))))) (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.const M 2) (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) (Uniform.const M 1))) hQ) (Uniform.mul (Uniform.mul hA (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2)))) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW)) (Uniform.const M 1))))) (Uniform.pow (Uniform.mul hQ (Uniform.mul (Uniform.mul hA (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2)))) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW)) (Uniform.const M 1)))) 2)) (Uniform.mul hQ (Uniform.pow (Uniform.mul hQ (Uniform.mul (Uniform.mul hA (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2)))) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul hn hW)) (Uniform.const M 1)))) 2))) (Uniform.const M 100))
  have field11 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).tensorCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul hn hcarry) hZ) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) 4)) (Uniform.const M (TernaryPairedColumnEnumeration.width K))) (Uniform.const M 5)
  have field12 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).tensorWord) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.const M ((2 * 4 ^ fixedLength m + 2) ^ 2)) (Uniform.add hJ (Uniform.const M 2))) (Uniform.mul (Uniform.mul hn hcarry) hZ)) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) 4)) (Uniform.mul (Uniform.const M 4) (Uniform.add (Uniform.add (Uniform.add (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) 4) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) 5)) (Uniform.add hJ (Uniform.const M 2))) (Uniform.const M 8)))
  have field13 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).potentialWord) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M 10) (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (TernaryPairedColumnEnumeration.width K + 1)) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (TernaryPairedColumnEnumeration.width K))) (Uniform.const M (TernaryPairedColumnEnumeration.width K))) (Uniform.add hJ (Uniform.const M 2))) (Uniform.const M 2))) (Uniform.mul (Uniform.mul (Uniform.const M 2) (Uniform.add (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (TernaryPairedColumnEnumeration.width K)) (Uniform.const M 1))) (Uniform.add (Uniform.mul (Uniform.const M (LightTernaryPairedPolynomial.polynomial K).coefficient.toNat) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.pow hQ 2) (Uniform.pow hn 2)) (Uniform.pow hW 2)) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2))) 2)) (Uniform.const M 1)) (LightTernaryPairedPolynomial.polynomial K).degree)) (Uniform.const M 1)))) (Uniform.mul (Uniform.const M (LightTernaryPairedPolynomial.polynomial K).coefficient.toNat) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.pow hQ 2) (Uniform.pow hn 2)) (Uniform.pow hW 2)) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2))) 2)) (Uniform.const M 1)) (LightTernaryPairedPolynomial.polynomial K).degree))) (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.mul hn hcarry) hZ) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (TernaryPairedColumnEnumeration.width K))) (Uniform.mul (Uniform.const M (LightTernaryPairedPolynomial.polynomial K).coefficient.toNat) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.pow hQ 2) (Uniform.pow hn 2)) (Uniform.pow hW 2)) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.const M (2 ^ (2 * H))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * H))) (Uniform.const M ((2 * 4 ^ fixedLength m + 1) ^ 2))) 2)) (Uniform.const M 1)) (LightTernaryPairedPolynomial.polynomial K).degree)))
  have field14 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).spanCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul hp hJ
  have field15 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).originalMatrixCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul (Uniform.mul hn hcarry) (Uniform.add hJ (Uniform.const M 2))
  have field16 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).menuCells) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.mul (Uniform.pow (Uniform.mul (Uniform.const M (8 * p ^ (4 * K + 1))) (Uniform.add hJ (Uniform.const M 3))) 2) (Uniform.add hJ (Uniform.const M 2))
  have field17 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).budgets) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add hB (Uniform.mul hD (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.mul hn hcarry) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.mul hn hn)) hn) hJ) (Uniform.const M 2)) (Uniform.mul hn hcarry)) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.const M (p ^ (2 * K)))) (Uniform.const M drift)) (Uniform.const M scale)) (Uniform.const M (2 * K))) (Uniform.const M 100)))) (Uniform.mul h9 (Uniform.pow hn 2))
  have field18 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).depth) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add hn (Uniform.mul (Uniform.const M 5) (Uniform.mul (Uniform.const M (fixedLength m)) hj))) hj) hJ) (Uniform.const M 100)
  have field19 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).reporterWord) := by
    have h2N : Uniform M (fun _ _ j=>2^(2*(fixedLength m*j)+1)) := by
      have hh := (Uniform.const M 2).mul hQ
      convert hh using 1
      funext n U j
      rw [pow_succ,show 2*(fixedLength m*j)=(2*fixedLength m)*j by ring,pow_mul]
      norm_num [pow_mul]
      ring
    dsimp only [numbers,WeightedGlobalMomentDetectorResources.coefficient,WeightedGlobalMomentDetectorResources.degree,
      WeightedGlobalMomentChannelResources.need,WeightedGlobalArenaPairMass.envelope]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M ((LightMomentDeterminant.wordCoefficient H).toNat + 1)) (Uniform.pow (Uniform.add (Uniform.mul (Uniform.mul (Uniform.const M (M ^ base maps cap)) (Uniform.pow (Uniform.add hn (Uniform.const M 1)) (2 * base maps cap + 2))) (Uniform.const M (2 ^ (2 * H)))) (Uniform.const M 1)) (LightMomentDeterminant.wordDegree H + 1))) (Uniform.mul (Uniform.const M (2 * H + 1)) (Uniform.add (Uniform.mul (Uniform.const M (M ^ base maps cap)) (Uniform.pow (Uniform.add hn (Uniform.const M 1)) (2 * base maps cap + 2))) (Uniform.const M 1)))) (Uniform.const M 5)) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) ((2 * H + 1) * (LightMomentDeterminant.wordDegree H + 1)))) (Uniform.mul (Uniform.mul (Uniform.const M (WeightedGlobalMomentChannelResources.coefficient (2 * H))) (Uniform.add (Uniform.mul (Uniform.const M (M ^ base maps cap)) (Uniform.pow (Uniform.add hn (Uniform.const M 1)) (2 * base maps cap + 2))) (Uniform.const M 1))) (Uniform.pow (Uniform.add hU (Uniform.const M 1)) (2 * (2 * H) + 1)))) (Uniform.mul (Uniform.const M 2) hn)) h2N) (Uniform.const M 16)) (Uniform.add (Uniform.add (Uniform.add (Uniform.mul hn hn) hn) hp) (Uniform.const M 16))) (Uniform.mul (Uniform.const M 2) hU)) (Uniform.const M 3)
  have field20 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).reporterCells) := by
    dsimp only [numbers]
    exact Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.const M (2 * H + 1)) (Uniform.add (Uniform.mul (Uniform.mul hn hcarry) hZ) (Uniform.const M 1))) (Uniform.mul (Uniform.const M 3) (Uniform.mul (Uniform.mul hn hcarry) hZ))) (Uniform.mul (Uniform.const M 4) hn)) (Uniform.const M 2)) (Uniform.add (Uniform.mul (Uniform.const M 2) (Uniform.mul (Uniform.const M (fixedLength m)) hj)) (Uniform.const M 1))
  have field21 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).candidateScore) := by
    dsimp only [numbers]
    exact Uniform.add (Uniform.pow hn 2) (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.mul hscale (Uniform.mul (Uniform.mul hn hcarry) hZ)) (Uniform.pow (Uniform.pow (Uniform.mul hn hW) 2) K)) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (((2 * K).factorial * (2 * 4 ^ fixedLength m + 1) ^ (2 * K)) ^ 2)))
  have field22 : Uniform M (fun n U j => (numbers maps τ cap M b K H drift scale n U j).prefixHeader) := by
    dsimp only [numbers,weight,WeightedGlobalMomentWeightBounds.leftBound,
      LightTernaryInitialBudgets.word,LightTernaryInitialBudgets.initial,
      LightTernaryAppendKeys.word,LightSignedRowHash.word]
    exact Uniform.add (Uniform.const M 106) (Uniform.mul (Uniform.const M 100) (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add hj (Uniform.const M m)) (Uniform.const M p)) hp) (Uniform.const M (fixedAlpha m 2))) (Uniform.const M (WeightedGlobalArenaSourceSetup.alphaRank m))) (Uniform.const M (2 * 4 ^ fixedLength m))) hJ) (Uniform.mul (Uniform.const M (fixedLength m)) hj)) (Uniform.mul (Uniform.const M (208583773991487092479797000000000000000000000 * m)) hj)) (Uniform.mul (Uniform.const M 2) (Uniform.mul (Uniform.const M (fixedLength m)) hj))) hFp) hQ) (Uniform.mul hp (Uniform.const M p))) (Uniform.mul (Uniform.const M (fixedAlpha m 2)) hj)) hA) (Uniform.mul (Uniform.const M (WeightedGlobalArenaSourceSetup.alphaRank m)) hj)) (Uniform.mul (Uniform.add (Uniform.mul (Uniform.const M (fixedLength m)) hj) (Uniform.const M 1)) hQ)) (Uniform.mul (Uniform.mul (Uniform.const M (fixedLength m)) hj) hQ)) (Uniform.add (Uniform.mul (Uniform.const M 3411048638174217874777508) (Uniform.mul (Uniform.const M (WeightedGlobalArenaSourceSetup.alphaRank m)) hj)) (Uniform.mul (Uniform.const M 7473793125687914907468) (Uniform.mul (Uniform.const M (fixedAlpha m 2)) hj)))) hR) (Uniform.mul hB (Uniform.const M (p ^ (2 * K))))) (Uniform.mul (Uniform.mul h9 (Uniform.pow hn 2)) (Uniform.const M 9))) (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.mul hn hcarry) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.mul hn hn)) hn) hJ) (Uniform.const M 2)) (Uniform.mul hn hcarry)) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.const M (p ^ (2 * K)))) (Uniform.const M drift)) (Uniform.const M scale)) (Uniform.const M (2 * K))) (Uniform.const M 100)) hD) (Uniform.const M drift)) (Uniform.const M scale))) (Uniform.mul (Uniform.mul (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.add (Uniform.mul (Uniform.mul (Uniform.mul (Uniform.mul hn hcarry) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.mul hn hn)) hn) hJ) (Uniform.const M 2)) (Uniform.mul hn hcarry)) (Uniform.pow hn (2 * K))) (Uniform.pow (Uniform.add hJ (Uniform.const M 2)) (2 * K))) (Uniform.const M (LightTernaryInitialBudgets.determinantBound K b ^ 2))) (Uniform.const M (p ^ (2 * K)))) (Uniform.const M drift)) (Uniform.const M scale)) (Uniform.const M (2 * K))) (Uniform.const M 100)) hD) (Uniform.const M drift))) (Uniform.const M 9)))
  have result := field0.add (field1.add (field2.add (field3.add (field4.add (field5.add (field6.add (field7.add (field8.add (field9.add (field10.add (field11.add (field12.add (field13.add (field14.add (field15.add (field16.add (field17.add (field18.add (field19.add (field20.add (field21.add (field22.add (Uniform.const M 0)))))))))))))))))))))))
  convert result using 1
  funext n U j
  exact Numbers.sum_list _

/-- The fourth power also pays the selector's score/denominator products
and all fixed-size control sums. -/
def envelope {p m F : ℕ} [Fact p.Prime] (maps : Fin F→Weight m p)
    (τ cap M b K H drift scale n U j : ℕ) : ℕ :=
  (total maps τ cap M b K H drift scale n U j+1)^4

/-- Fixed constants for the complete concrete prefix envelope. -/
theorem fixed_capacity_all {p m F M b : ℕ} [Fact p.Prime]
    (maps : Fin F→Weight m p) (τ cap K H drift scale : ℕ)
    (hM : 1<M) (hb : 1<b) :
    ∃ D E : ℕ, ∀ n U j, j≤Nat.clog M (n^2) →
      envelope maps τ cap M b K H drift scale n U j≤capacity D E (n+U) := by
  have hu := ((numbers_uniform maps τ cap K H drift scale hM hb).add (Uniform.const M 1)).pow 4
  unfold Uniform at hu
  obtain ⟨D,E,h⟩ := hu
  refine ⟨D,E,fun n U j hj=>?_⟩
  exact (h n U j hj).trans
    (Nat.mul_le_mul_right _ (by omega : D≤256*(D+1)))

/-- These are universal compile-time constants for every literal entry of
our actual prefix footprint list, rather than a resource-oracle premise. -/
theorem fixed_capacity {p m F M b : ℕ} [Fact p.Prime]
    (maps : Fin F→Weight m p) (τ cap K H drift scale : ℕ)
    (hM : 1<M) (hb : 1<b) :
    ∃ D E : ℕ, ∀ n U j, j≤Nat.clog M (n^2) →
      ∀ v∈(numbers maps τ cap M b K H drift scale n U j).list,
        v≤capacity D E (n+U) := by
  obtain ⟨D,E,h⟩ := fixed_capacity_all maps τ cap K H drift scale hM hb
  refine ⟨D,E,fun n U j hj v hv=>?_⟩
  have hvsum := List.le_sum_of_mem hv
  have hp : total maps τ cap M b K H drift scale n U j+1≤
      (total maps τ cap M b K H drift scale n U j+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (by omega : 1≤total maps τ cap M b K H drift scale n U j+1) (by decide : 1≤4)
  exact hvsum.trans ((Nat.le_succ _).trans (hp.trans (h n U j hj)))


/-- The initializer exponent itself also fits the fixed capacity constant,
even when both runtime inputs are zero. -/
theorem fixed_capacity_constants {p m F M b : ℕ} [Fact p.Prime]
    (maps : Fin F→Weight m p) (τ cap K H drift scale : ℕ)
    (hM : 1<M) (hb : 1<b) :
    ∃ D E : ℕ, E≤D ∧ ∀ n U j, j≤Nat.clog M (n^2) →
      envelope maps τ cap M b K H drift scale n U j≤capacity D E (n+U) := by
  obtain ⟨D,E,h⟩ := fixed_capacity_all maps τ cap K H drift scale hM hb
  refine ⟨D+E,E,by omega,fun n U j hj => (h n U j hj).trans ?_⟩
  unfold capacity
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end ThreeSum.WeightedGlobalArenaPrefixFootprints
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


