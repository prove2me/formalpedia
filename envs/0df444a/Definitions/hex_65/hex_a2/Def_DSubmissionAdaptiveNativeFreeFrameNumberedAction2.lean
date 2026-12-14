-- Prove2me | Definitions.hex_65.hex_a2.Def_DSubmissionAdaptiveNativeFreeFrameNumberedAction2
-- name    : DSubmissionAdaptiveNativeFreeFrameNumberedAction2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:22:25.520312+00:00
-- url     : https://prove2.me/theorems/65a2148f-c8cd-5e02-b49f-24a6fb11555f
-- title:
--   D module Submission.AdaptiveNative.FreeFrameNumberedAction
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_11.hex_d2.Def_DSubmissionAdaptiveNativeFreeFrameRectangleAction
import Definitions.hex_49.hex_46.Def_DSubmissionAdaptiveNativeFreeRectangleBill2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The actual emitted free-cache fragment on arbitrary packed data -/
namespace AdaptiveDFT.FreeFrameNumberedAction
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf)
open ChargedFrameKernel (aux bundle)
open FreeFrameCanonicalBinding (ht)
open FreeFrameQueryAction (Local auxChart routeChart)
open LinearFreeEndpointBanksRAM (Orthogonal)
open LinearFreeChartNumbering (Proper)
open ChargedFrameBanksRAM (words)
open FreeRectangleCacheRead (numberedCache routeBank endpoints)
open MiddleGradeInjectionRAM (Data)
open FreeRectangleEndpointsRAM (mapAt dataRow count)
open RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveAxisPassRAM (ChildPort)
open PreparedRectangleInvoice (pieceWidths)
noncomputable section

theorem height_bounds {L a : ℕ} (ha : Even a) (T : LinearFreeProjectionRAM.Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) : 0<ht L a T dst ∧ ht L a T dst≤aux L a := by
  let cut := LinearFreeChartNumbering.cut (L:=L) (a:=a) T
  have hc : 0<cut.val := by change 0<_+1; omega
  have hd : cut.val<aux L a+1 := cut.isLt.trans_eq (LinearFreeChartNumbering.dimension T hp ha)
  cases dst <;> change (0<_ ∧ _≤aux L a)
  · exact ⟨hc,Nat.le_of_lt_succ hd⟩
  · change 0<aux L a+1-cut.val ∧ aux L a+1-cut.val≤aux L a; omega

theorem visits {H m h f : ℕ} (hs : m+h≤H) (hh : 0<h) (hf : 0<f) :
    0<count H m h f := by
  have hH : 0<H := by omega
  have e := LinearBundleAxesRAM.auxiliary_axes (m:=m) (h:=h) hH hs
  change 0<(if f*(LinearBundleRAM.axes (LinearBundleAxesRAM.table H m h H)).card=0 then 0 else _)
  rw [e,if_neg (Nat.ne_of_gt (by positivity))]
  exact Nat.two_pow_pos _

set_option maxHeartbeats 2200000 in
/-- Read any local destination label in a numbered cache. The grade action
uses the original global source row and its computed one-based rank. -/
theorem image {L a k m f s V : ℕ} (ha : Even a) (norm weight : ℂ) (spec : Tape ℂ)
    (v : Bool → Fin (2^(s*k)) → Anchors L a) (id : Bool → Fin (2^(s*k)) → ℕ)
    (hp : Proper L (a+2) (words (v true) (id true))) (ho : ∀ dst b,Orthogonal ha (words (v true) (id true)) hp dst (v dst b))
    (use : Handler ChildPort) (rin rout : ℕ) (R : FreePreparedPlanRAM.Ranks.T) (U : Data)
    (p : ℕ → ℕ) (cap : ℕ) (hf : 0<f) (hV : V=2^(f*(2*(m+aux L a)))) (hSpec : spec.len=2^(s*k))
    (hMix : FreeQueryMixingRAM.Enough (s*k) (2^(s*k)) V rout m rin cap)
    (hChild : let Y := numberedCache ha k m f V s norm weight spec v id hp ho
      ∀ q ∈ pieceWidths f (run FreeRectangleCacheRAM.fragment (Y,(rin,rout),R)).val.1,AtWidth use q (p q) cap)
    (mask : Local (s*k) → ℂ) (hspec : ∀ u,spec.look (FlatLabelConvolutionRAM.pack (s*k) u) 0=
      AdaptiveLinearCover.walsh mask u/Fintype.card (Local (s*k)))
    (t : Fin (2^(s*k))) (r : Fin rout) (hrank : ∀ j : Fin m,(R.look j.val (Tape.empty _)).look r.val 0≤rin)
    (y : Address (PackedHalf m (aux L a) f)) :
    let Y := numberedCache ha k m f V s norm weight spec v id hp ho
    let F := (run FreeRectangleCacheRAM.fragment (Y,(rin,rout),R)).val
    let loc := FlatLabelConvolutionRAM.packEquiv (s*k)
    FreeQueryMixingRAM.valueAt (FreeRectangleBill.image use F.1.2.2 U) t.val r.val (PackedWalshGauge.address m (aux L a) f y).val =
      ∑ b : Fin (2^(s*k)),((norm*(-weight))*mask (loc.symm t+loc.symm b))*((2:ℂ)^((L*a+2)*f)*
        ∑ j : Fin m,let rank := (R.look j.val (Tape.empty _)).look r.val 0
          if rank=0 then 0 else ∑ x : Address (PackedHalf m (aux L a) f),bundle ha (v false b) (v true t) j y x*
            ChargedBundleSemantics.scalar U (id false b) rank (PackedWalshGauge.address m (aux L a) f x).val) := by
  classical
  subst V
  intro Y F loc
  let V := 2^(f*(2*(m+aux L a)))
  let T := words (v true) (id true)
  let n := 2^(s*k)
  let E := fun (dst : Bool) => if dst then Y.2.2.1.2 else Y.2.2.1.1
  let M := routeBank Y
  let pool := LinearFreeChartSetupRAM.banks L (a+2) (words (v false) (id false)) T
  let zero : Fin n := ⟨0,Nat.two_pow_pos _⟩
  let H := m+aux L a
  let h := ht L a T
  let scale := norm*(-weight)
  let P := FreeRectangleBoundaryRAM.plan H m (h false) (h true) f rin rout (s*k) V scale
    (E false) (E true) spec (FreePreparedPlanRAM.queries m R (M false) (M true))
  have hsrc := congrArg (fun z : (Ty.p Ty.w LinearFreeChartSetupRAM.Plan).T => z.2.2)
    (LinearFreeEndpointBanksRAM.numbered_read ha T hp false (v false) (id false) (ho false) zero)
  have hdst := congrArg (fun z : (Ty.p Ty.w LinearFreeChartSetupRAM.Plan).T => z.2.2)
    (LinearFreeEndpointBanksRAM.numbered_read ha T hp true (v true) (id true) (ho true) zero)
  change (pool.1.look 0 _).2.2=h false at hsrc
  change (pool.2.look 0 _).2.2=h true at hdst
  have hF : F.1=(1,ChargedRectangleBoundaryRAM.Plan.blank,P) := by
    have he := FreeRectangleCacheRAM.fragment_ok H m (pool.1.look 0 (Ty.p Ty.w LinearFreeChartSetupRAM.Plan).blank).2.2 (pool.2.look 0 (Ty.p Ty.w LinearFreeChartSetupRAM.Plan).blank).2.2 f (s*k) V rin rout scale
      (E false) (E true) spec (M false) (M true) Y.1 R
    exact (congrArg Prod.fst he.result).trans (by rw [hsrc,hdst])
  have len (dst : Bool) : (E dst).len=n := by cases dst <;> rfl
  have hh (dst : Bool) : 0<h dst ∧ h dst≤aux L a := height_bounds ha T hp dst
  have span (dst : Bool) : m+h dst≤H := Nat.add_le_add_left (hh dst).2 m
  have price (dst : Bool) (hr : 0<(if dst then rout else rin)) :
      AtWidth use (f*(2*h dst)) (p (f*(2*h dst))) cap := by
    apply hChild
    change _∈pieceWidths f F.1
    rw [hF]
    change _∈List.replicate ((E false).len*rin*count H m (h false) f) (f*(2*h false))++
      List.replicate ((E true).len*rout*count H m (h true) f) (f*(2*h true))
    have pos := visits (span dst) (hh dst).1 hf
    cases dst
    · apply List.mem_append_left
      exact List.mem_replicate.mpr ⟨(Nat.mul_pos (Nat.mul_pos (len false ▸ Nat.two_pow_pos _) hr) pos).ne',rfl⟩
    · apply List.mem_append_right
      exact List.mem_replicate.mpr ⟨(Nat.mul_pos (Nat.mul_pos (len true ▸ Nat.two_pow_pos _) hr) pos).ne',rfl⟩
  let tags := fun dst (b : Local (s*k)) => v dst (loc b)
  let orth := fun dst (b : Local (s*k)) => ho dst (loc b)
  have read (dst : Bool) (b : Local (s*k)) :=
    FreeRectangleCacheRead.auxiliary_at ha k m f V s norm weight spec v id hp ho dst (loc b)
  have htape (dst : Bool) (b : Local (s*k)) : mapAt (if dst then E true else E false) (FlatLabelConvolutionRAM.pack (s*k) b)=
      (auxChart (m:=m) (f:=f) ha T hp tags orth dst b).tape := by
    have a := congrArg Prod.snd (read dst b)
    have e := FreeFrameCanonicalBinding.auxiliary ha T hp dst (tags dst b) (orth dst b) m f
    cases dst <;> exact a.trans e.symm
  have hroute (dst : Bool) (j : Fin m) (b : Local (s*k)) :
      ((if dst then M true else M false).look j.val (Tape.empty _)).look (FlatLabelConvolutionRAM.pack (s*k) b) (Tape.empty _)=
        (routeChart (f:=f) ha T hp tags orth dst j b).tape := by
    have a := FreeRectangleCacheRead.route_at ha k m f V s norm weight spec v id hp ho dst j (loc b)
    have e := FreeFrameCanonicalBinding.alignment ha T hp dst (tags dst b) (orth dst b) j f
    cases dst <;> exact a.trans e.symm
  have hcap : spec.len+2*(spec.len*V)+V*2^(s*k)+rin+(s*k)+5≤cap := by
    have enough (N Z e a b c M : ℕ) (h : FreeQueryMixingRAM.Enough e N Z a b c M) :
        N+2*(N*Z)+Z*2^e+c+e+5≤M := by unfold FreeQueryMixingRAM.Enough at h; omega
    rw [hSpec]
    exact enough n V (s*k) rout m rin cap hMix
  have res := FreeFrameRectangleAction.image ha T hp tags orth use rin rout hf (fun d => (hh d).1) span scale
    (E false) (E true) spec R (M false) (M true) U hSpec (len false) (len true) htape hroute
    (fun d => p (f*(2*h d))) cap price hcap mask hspec (loc.symm t) r hrank y
  have hloc : FlatLabelConvolutionRAM.pack (s*k) (loc.symm t)=t.val := congrArg Fin.val (loc.apply_symm_apply t)
  rw [hloc] at res
  rw [hF]
  refine res.trans ?_
  rw [←loc.sum_comp]
  apply sum_congr rfl; intro b _
  have er := congrArg Prod.fst (read false b)
  have idx : FreeRectangleEndpointsRAM.indexAt false (E false) (FlatLabelConvolutionRAM.pack (s*k) b)=id false (loc b) := er
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply,tags]
  congr 2
  apply sum_congr rfl; intro j _
  split
  · rfl
  · apply sum_congr rfl; intro x _
    unfold dataRow FreeRectangleEndpointsRAM.labelAt
    rw [idx]
    rfl

end
end AdaptiveDFT.FreeFrameNumberedAction


