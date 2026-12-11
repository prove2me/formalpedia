-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_errata_family_build_rates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:59:32.260746+00:00
-- url     : https://prove2.me/submissions/ef86eb9f-8283-45c5-ac18-7c1e4fe02693

import Definitions.hex_86.hex_6f.Def_DynApproxIdx_Main_NativeErrataFamilyRates

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataFamilyRates DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataRoutingPassBounds (factor depthBound symbolBound)
open DynApproxIdx.Main.NativeErrataPayloadInvoke (Header)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
open DynApproxIdx.Main.NativeMergeCatalog (Model)

private theorem sortBound (lex : Model) (n L : ℕ) (limit : Nat.clog 2 (n+1)≤L) :
    NativeSortCatalog.Rate lex n*Nat.clog 2 (max 1 n)≤(lex.budget+22)*L*(n+1) := by
  have logle : Nat.clog 2 (max 1 n)≤L := (Nat.clog_mono_right 2 (show max 1 n ≤ n+1 by omega)).trans limit
  have rate : NativeSortCatalog.Rate lex n≤(lex.budget+22)*(n+1) := by
    unfold NativeSortCatalog.Rate
    nlinarith
  exact (Nat.mul_le_mul rate logle).trans (by ring_nf;exact le_rfl)

private theorem groupBound (n L : ℕ) (limit : Nat.clog 2 (n+1)≤L) :
    NativeGroupAndRouteNumericTags.work n ≤ groupRate L*(n+1) := by
  unfold NativeGroupAndRouteNumericTags.work groupRate
  have last : (26+8*Nat.clog 2 (n+1))*(2*n+1)≤(26+8*L)*(2*(n+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ 28*(n+1)+(26+8*L)*(2*(n+1)) := by omega
    _ = _ := by ring

theorem solution : NativeErrataFamilyRates.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro back x lex xs L log
    let n:=xs.length
    let K:=(x.pieces+4)*x.parts
    have sort := sortBound lex n L log
    have numeric := sortBound (NativePackedSymbolRouting.model (cap x.σ) x.g (NativeErrataPreparedFamilyRoot.depths back xs)) n L log
    change _≤(24*L)*(n+1) at numeric
    have group := groupBound n L log
    have majority : NativeCompactMajorityControl.work n x.pieces x.parts x.allowance≤
        (49+K+(x.allowance+6)*(1+2*L))*(n+1) := by
      change 7+(42+K)*n+(x.allowance+6)*(n*(1+2*Nat.clog 2 (n+1)))≤_
      have last : (x.allowance+6)*(n*(1+2*Nat.clog 2 (n+1)))≤(x.allowance+6)*((n+1)*(1+2*L)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by change Nat.clog 2 (n+1)≤L at log;omega))
      calc
        _ ≤ (49+K)*(n+1)+(x.allowance+6)*((n+1)*(1+2*L)) := by
          exact Nat.add_le_add (by nlinarith) last
        _ = _ := by ring
    have tags : NativeErrataDepthTags.work n x.pieces x.parts≤(28+K)*(n+1) := by
      change 2+(26+K)*n ≤ _
      nlinarith
    change (3*n+5+NativeSortCatalog.Rate lex n*Nat.clog 2 (max 1 n))+
      NativeCompactMajorityControl.work n x.pieces x.parts x.allowance+4+
      NativeErrataDepthTags.work n x.pieces x.parts+28+6*n+
      NativeSortCatalog.Rate (NativePackedSymbolRouting.model (cap x.σ) x.g (NativeErrataPreparedFamilyRoot.depths back xs)) n*
        Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ≤ rootRate x lex L*(n+1)
    calc
      _ ≤ (46*(n+1))+((lex.budget+22)*L)*(n+1)+(49+K+(x.allowance+6)*(1+2*L))*(n+1)+
            (28+K)*(n+1)+(24*L)*(n+1)+groupRate L*(n+1) := by omega
      _ = _ := by dsimp [rootRate,K,n];ring
  · intro back x h majority depth db L log
    let n:=db.length
    let ts:=NativeErrataSymbolTags.values back 0 (NativeErrataDepthSuffixSymbols.keys back majority depth
      (NativeErrataAllocatePayload.Allocated h x.start n) db)
    have sort := sortBound (NativePackedSymbolRouting.model (cap x.σ) x.g ts) n L log
    change _ ≤ 24*L*(n+1) at sort
    have group := groupBound n L log
    change ((factor h.stride+15*x.parts+4*x.height+31)*n+80+
      NativeSortCatalog.Rate (NativePackedSymbolRouting.model (cap x.σ) x.g ts) n*Nat.clog 2 (max 1 n)+
      NativeGroupAndRouteNumericTags.work n)+14*n+17 ≤ suffixRate x h L*(n+1)
    have active : (factor h.stride+15*x.parts+4*x.height+31)*n+80+14*n+17≤
        (factor h.stride+15*x.parts+4*x.height+142)*(n+1) := by nlinarith
    calc
      _ ≤ (factor h.stride+15*x.parts+4*x.height+142)*(n+1)+(24*L)*(n+1)+groupRate L*(n+1) := by omega
      _ = _ := by dsimp [suffixRate,n];ring
  · intro n h log stride L hlim clog
    constructor
    · have a : 419*log≤(2*419)*(n+1) := by omega
      have b : (3+factor stride)*h*n≤(3+factor stride)*(L+1)*(n+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hlim) (by omega)
      have c : (3+2*factor stride)*n≤(3+2*factor stride)*(n+1) := Nat.mul_le_mul_left _ (by omega)
      unfold symbolBound symbolRate
      calc
        _ ≤ (2*419)*(n+1)+28*(n+1)+(3+factor stride)*(L+1)*(n+1)+(3+2*factor stride)*(n+1) := by omega
        _ = _ := by ring
    · have a : 307*log≤(2*307)*(n+1) := by omega
      have b : 17*(h+1)*n ≤ 17*(L+2)*(n+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      unfold depthBound depthRate
      calc
        _ ≤ (2*307)*(n+1)+26*(n+1)+17*(L+2)*(n+1) := by omega
        _ = _ := by ring
  · intro h dbs
    induction dbs with
    | nil => simp
    | cons db dbs ih =>
      have first : NativeErrataBucketPass.budget h db ≤ bucketRate h*(db.length+1) := by
        change factor h.stride*db.length+44≤(factor h.stride+44)*(db.length+1)
        nlinarith
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      calc
        _ ≤ bucketRate h*(db.length+1)+bucketRate h*((dbs.map List.length).sum+dbs.length) :=
          Nat.add_le_add first ih
        _ = _ := by ring
