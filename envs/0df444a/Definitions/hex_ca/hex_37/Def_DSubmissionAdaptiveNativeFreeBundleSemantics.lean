-- Prove2me | Definitions.hex_ca.hex_37.Def_DSubmissionAdaptiveNativeFreeBundleSemantics
-- name    : DSubmissionAdaptiveNativeFreeBundleSemantics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:59:38.693586+00:00
-- url     : https://prove2.me/theorems/ca375eea-25ec-5e94-af0f-8a44d3d2fe88
-- title:
--   D module Submission.AdaptiveNative.FreeBundleSemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3b.hex_d6.Def_DSubmissionAdaptiveNativeChargedBundleSemantics
import Definitions.hex_2b.hex_4a.Def_DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Arbitrary-data Walsh kernels of the free rectangle endpoints -/

namespace AdaptiveDFT.FreeBundleSemantics
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open FreeRectangleEndpointsRAM (flags bundled rowImage signed)
open BundleFiberSemantics (entry)
open ChargedBundleSemantics (Chart code wordAt wordAt_loc reindex signed_eq)
open MiddleGradeInjectionRAM (Data)
noncomputable section

def pick (H m h : ℕ) := LinearBundleRAM.selected (flags H m h)

theorem bundle (use : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ)
    (hH : 0 < H) (hspan : m+h≤H) (hh : 0 < h) (hf : 0 < f)
    (hv : v.len=2^(f*(2*H))) (price cap : ℕ)
    (huse : AtWidth use (f*(2*h)) price cap) (y : Bits (f*(2*H))) :
    (bundled use H m h f v).look ((bits _).loc y) 0 =
      ∑ x : Bits (f*(2*H)), entry (pick H m h) y x * v.look ((bits _).loc x) 0 := by
  let F := flags H m h
  have hc : (LinearBundleRAM.axes F).card=2*h := LinearBundleAxesRAM.auxiliary_axes hH hspan
  have hF : 0 < F.len := by change 0 < 2*H; omega
  have hF' : F.len=2*H := rfl
  have hu : 0 < f*(LinearBundleRAM.axes F).card := by rw [hc]; positivity
  change (ChargedRectangleBundlesRAM.routed use F f v).look ((bits _).loc y) 0=_
  exact BundleFiberSemantics.routed_kernel use F f v hF (hF'.symm ▸ hv) price cap hu (hc.symm ▸ huse) y

def sourceEntry {H m h f : ℕ} (S : Chart (f*(2*H))) (y x : Bits (f*(2*H))) : ℂ :=
  entry (pick H m h) y (wordAt S x) * signed (code S x).2 1

def targetEntry {H m h f : ℕ} (D : Chart (f*(2*H))) (y x : Bits (f*(2*H))) : ℂ :=
  signed (code D y).2 1 * entry (pick H m h) (wordAt D y) x

/-- Expand a compiled source pool row using its original physical source
indices. The input bank and the row values are arbitrary. -/
theorem source (use : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ) (scale : ℂ)
    (S : Chart (f*(2*H))) (hH : 0 < H) (hspan : m+h≤H) (hh : 0 < h) (hf : 0 < f)
    (price cap : ℕ) (huse : AtWidth use (f*(2*h)) price cap) (y : Bits (f*(2*H))) :
    (rowImage false use H m h f scale S.tape v).look ((bits _).loc y) 0 =
      ∑ x : Bits (f*(2*H)), sourceEntry (m:=m) (h:=h) S y x * v.look ((bits _).loc x) 0 := by
  let k := f*(2*H)
  let X := FreeRectangleEndpointsRAM.reindexed false S.tape v scale
  have hX : X.len=2^k := (FreeRectangleEndpointsRAM.reindexed_len ..).trans S.length
  change (bundled use H m h f X).look ((bits k).loc y) 0=_
  rw [bundle use H m h f X hH hspan hh hf hX price cap huse y,←Equiv.sum_comp (reindex S)]
  apply sum_congr rfl
  intro x _
  change entry (pick H m h) y (wordAt S x) * X.look ((bits k).loc (wordAt S x)) 0=_
  rw [wordAt_loc S x,show (code S x).1=(S.tape.look ((bits k).loc x) (0,0)).1 from rfl]
  rw [FreeRectangleEndpointsRAM.ingress_at S.tape v scale S.bounded S.injective ((bits k).loc x)
    ((bits k).bd x |>.trans_eq S.length.symm),signed_eq]
  unfold sourceEntry code
  ring

/-- The destination pool reads one transform of the query-summed row,
with the exact generated chart sign and rectangle scale. -/
theorem target (use : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ) (scale : ℂ)
    (D : Chart (f*(2*H))) (hH : 0 < H) (hspan : m+h≤H) (hh : 0 < h) (hf : 0 < f)
    (hv : v.len=2^(f*(2*H))) (price cap : ℕ)
    (huse : AtWidth use (f*(2*h)) price cap) (y : Bits (f*(2*H))) :
    (rowImage true use H m h f scale D.tape v).look ((bits _).loc y) 0 =
      scale * ∑ x : Bits (f*(2*H)), targetEntry (m:=m) (h:=h) D y x * v.look ((bits _).loc x) 0 := by
  let k := f*(2*H)
  change (FreeRectangleEndpointsRAM.reindexed true D.tape (bundled use H m h f v) scale).look ((bits k).loc y) 0=_
  rw [FreeRectangleEndpointsRAM.readout_at _ _ _ _ ((bits k).bd y |>.trans_eq D.length.symm)]
  change scale*signed (code D y).2 ((bundled use H m h f v).look (code D y).1 0)=_
  rw [←wordAt_loc D y,bundle use H m h f v hH hspan hh hf hv price cap huse (wordAt D y),signed_eq]
  unfold targetEntry
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mix_cell (ell V B : ℕ) (spec : Tape ℂ) (Q : Tape FreeQueryMixingRAM.Query.T) (X : Data)
    (e r x : ℕ) (he : e<spec.len) (hr : r<B) (hx : x<V) :
    FreeQueryMixingRAM.valueAt (FreeQueryMixingRAM.image ell V B spec Q X) e r x =
      ∑ j ∈ range Q.len, (FreeQueryMixingRAM.edgeAt ell V spec Q X j r).look (e*V+x) 0 := by
  simp only [FreeQueryMixingRAM.image,FreeQueryMixingRAM.valueAt,Tape.look_tab,
    if_pos he,if_pos hr,if_pos hx,FreeQueryMixingRAM.sumTo]
  apply sum_congr rfl
  intro j hj
  simp only [FreeQueryMixingRAM.prepared,Tape.look_tab,if_pos (mem_range.mp hj),if_pos hr]

/-- Since the destination pool is linear, its single execution can be
expanded as a sum of kernel terms for each actual grade query. -/
theorem target_queries (use : Handler ChildPort) (H m hs hd f rin rout ell : ℕ)
    (scale : ℂ) (S D : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (Q : Tape FreeQueryMixingRAM.Query.T) (X : Data) (e r : ℕ)
    (hH : 0 < H) (hspan : m+hd≤H) (hh : 0 < hd) (hf : 0 < f)
    (he : e<D.len) (hSpec : e<spec.len) (hr : r<rout)
    (C : Chart (f*(2*H))) (hC : FreeRectangleEndpointsRAM.mapAt D e=C.tape)
    (price cap : ℕ) (huse : AtWidth use (f*(2*hd)) price cap) (y : Bits (f*(2*H))) :
    let V := 2^(f*(2*H))
    let U := FreeRectangleBoundaryRAM.prepared use H m hs f rin scale S X
    FreeQueryMixingRAM.valueAt (FreeRectangleBoundaryRAM.image use H m hs hd f rin rout ell V scale S D spec Q X)
      e r ((bits _).loc y) =
        scale * ∑ j ∈ range Q.len, ∑ x : Bits (f*(2*H)),
          targetEntry (m:=m) (h:=hd) C y x *
            (FreeQueryMixingRAM.edgeAt ell V spec Q U j r).look (e*V+(bits _).loc x) 0 := by
  intro V U
  let Y := FreeQueryMixingRAM.image ell V rout spec Q U
  let row := FreeRectangleEndpointsRAM.dataRow true D Y e r
  have hv : row.len=V := (FreeQueryMixingRAM.image_rectangular ell V rout spec Q U).2 e hSpec |>.2 r hr
  unfold FreeQueryMixingRAM.valueAt FreeRectangleBoundaryRAM.image
  change (((FreeRectangleEndpointsRAM.image true use H m hd f rout scale D Y).look e (Tape.empty _)).look r
    (Tape.empty _)).look ((bits _).loc y) 0=_
  rw [FreeRectangleEndpointsRAM.image,Tape.look_tab,if_pos he,Tape.look_tab,if_pos hr,hC]
  change (rowImage true use H m hd f scale C.tape row).look ((bits _).loc y) 0=_
  rw [target use H m hd f row scale C hH hspan hh hf hv price cap huse y]
  congr 1
  have h (x : Bits (f*(2*H))) :
      row.look ((bits _).loc x) 0 =
        ∑ j ∈ range Q.len, (FreeQueryMixingRAM.edgeAt ell V spec Q U j r).look (e*V+(bits _).loc x) 0 :=
    mix_cell ell V rout spec Q U e r ((bits _).loc x) hSpec hr ((bits _).bd x)
  simp only [h,mul_sum]
  exact sum_comm

/-- A source alignment and coset convolution evaluate the shared endpoint
kernel on an arbitrary input bank. The output index is still the actual
signed alignment used by the query program. -/
theorem query_sources (use : Handler ChildPort) (H m hs f rin ell rank : ℕ)
    (scale : ℂ) (S : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spec : Tape ℂ)
    (A D : FreeQueryMixingRAM.Routes.T) (X : Data)
    (hH : 0 < H) (hspan : m+hs≤H) (hh : 0 < hs) (hf : 0 < f)
    (hr : rank≠0) (hR : rank≤rin) (hSpec : spec.len=2^ell) (hS : S.len=2^ell)
    (C T : AdaptiveLinearCover.Bits (Fin ell) → Chart (f*(2*H)))
    (hC : ∀ v, FreeRectangleEndpointsRAM.mapAt S (FlatLabelConvolutionRAM.pack ell v)=(C v).tape)
    (hT : ∀ v, A.look (FlatLabelConvolutionRAM.pack ell v) (Tape.empty _)=(T v).tape)
    (hD : FreeQueryMixingRAM.Bounded spec.len (2^(f*(2*H))) D)
    (price cap : ℕ) (huse : AtWidth use (f*(2*hs)) price cap)
    (hcap : spec.len+2*(spec.len*2^(f*(2*H)))+2^(f*(2*H))*2^ell+rank+ell+5≤cap)
    (mask : AdaptiveLinearCover.Bits (Fin ell) → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0 =
      AdaptiveLinearCover.walsh mask u / Fintype.card (AdaptiveLinearCover.Bits (Fin ell)))
    (l : AdaptiveLinearCover.Bits (Fin ell)) (z : Bits (f*(2*H))) :
    let V := 2^(f*(2*H))
    let U := FreeRectangleBoundaryRAM.prepared use H m hs f rin scale S X
    let e := FreeQueryMixingRAM.chartAt D (FlatLabelConvolutionRAM.pack ell l) ((bits _).loc z)
    let n := (bits (f*(2*H))).index.symm ⟨e.1,hD _ (hSpec ▸ FlatLabelConvolutionRAM.pack_lt ell l) _ ((bits _).bd z)⟩
    (FreeQueryMixingRAM.edgeImage ell V rank spec A D U).look
        (FlatLabelConvolutionRAM.pack ell l*V+(bits _).loc z) 0 =
      FreeQueryMixingRAM.signedValue e.2
        (∑ v,
          let y := (reindex (T v)).symm n
          let x := FreeRectangleEndpointsRAM.dataRow false S X (FlatLabelConvolutionRAM.pack ell v) (rank-1)
          mask (l+v)*signed (code (T v) y).2
            (∑ w : Bits (f*(2*H)), sourceEntry (m:=m) (h:=hs) (C v) y w*x.look ((bits _).loc w) 0)) := by
  intro V U e n
  have label (i : ℕ) (hi : i<spec.len) : ∃ v, FlatLabelConvolutionRAM.pack ell v=i := by
    let ii : Fin (2^ell) := ⟨i,hSpec ▸ hi⟩
    exact ⟨(FlatLabelConvolutionRAM.packEquiv ell).symm ii,
      congrArg Fin.val ((FlatLabelConvolutionRAM.packEquiv ell).apply_symm_apply ii)⟩
  have bounds : FreeQueryMixingRAM.Bounded spec.len V A := by
    intro i hi j hj
    obtain ⟨v,hv⟩ := label i hi
    rw [←hv,FreeQueryMixingRAM.chartAt,hT]
    exact ((T v).bounded j (hj.trans_eq (T v).length.symm)).1.trans_eq (T v).length
  have inj : ∀ i<spec.len, ∀ a<V, ∀ b<V,
      (FreeQueryMixingRAM.chartAt A i a).1=(FreeQueryMixingRAM.chartAt A i b).1 → a=b := by
    intro i hi a ha b hb he
    obtain ⟨v,hv⟩ := label i hi
    rw [←hv,FreeQueryMixingRAM.chartAt,FreeQueryMixingRAM.chartAt,hT] at he
    exact (T v).injective a (ha.trans_eq (T v).length.symm) b (hb.trans_eq (T v).length.symm) he
  rw [←(FreeQueryMixingRAM.edge_ok ell V rank spec A D U cap bounds hD hcap).result]
  rw [FreeQueryMixingRAM.edge_convolution ell V rank spec A D U cap bounds hD hcap hSpec hr mask hspec l
    ((bits _).loc z) ((bits _).bd z)]
  unfold AdaptiveLinearCover.convolution
  congr 1
  apply sum_congr rfl
  intro v _
  let y := (reindex (T v)).symm n
  let i := FlatLabelConvolutionRAM.pack ell v
  have hi : i<spec.len := hSpec ▸ FlatLabelConvolutionRAM.pack_lt ell v
  have hy : (code (T v) y).1=e.1 := by
    rw [←wordAt_loc]
    change (bits _).loc (reindex (T v) ((reindex (T v)).symm n))=_
    rw [Equiv.apply_symm_apply]
    exact congrArg Fin.val ((bits _).index.apply_symm_apply _)
  have hchart : FreeQueryMixingRAM.chartAt A i ((bits _).loc y)=code (T v) y := by
    exact congrArg (fun M : Tape (ℕ×ℕ) => M.look ((bits _).loc y) (0,0)) (hT v)
  have hp := FreeQueryMixingRAM.packed_written spec.len V rank A U bounds inj i ((bits _).loc y)
    hi ((bits _).bd y)
  rw [hchart,hy] at hp
  change mask (l+v)*(FreeQueryMixingRAM.packed spec.len V rank A U).look (i*V+e.1) 0=_
  rw [hp]
  have hx := source use H m hs f (FreeRectangleEndpointsRAM.dataRow false S X i (rank-1))
    scale (C v) hH hspan hh hf price cap huse y
  have hrow : rank-1<rin := by omega
  have hi' : i<S.len := hS ▸ FlatLabelConvolutionRAM.pack_lt ell v
  have he' : FreeQueryMixingRAM.valueAt U i (rank-1) ((bits _).loc y)=
      (rowImage false use H m hs f scale (C v).tape
        (FreeRectangleEndpointsRAM.dataRow false S X i (rank-1))).look ((bits _).loc y) 0 := by
    simp only [U,FreeRectangleBoundaryRAM.prepared,FreeRectangleEndpointsRAM.image,FreeQueryMixingRAM.valueAt,
      Tape.look_tab,if_pos hi',if_pos hrow,show FreeRectangleEndpointsRAM.mapAt S i=(C v).tape from hC v]
  rw [he',hx]
  rfl

end
end AdaptiveDFT.FreeBundleSemantics


