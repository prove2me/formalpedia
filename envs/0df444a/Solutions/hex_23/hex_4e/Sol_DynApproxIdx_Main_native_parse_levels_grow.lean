-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_grow
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:19:12.839978+00:00
-- url     : https://prove2.me/submissions/876f84eb-475f-41e6-94c3-edd703e80f90

import Definitions.hex_35.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsGrow
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsGrow
open DynApproxIdx.Main.FixedScaleController (rowAddress rowAt)
open DynApproxIdx.Main.DirectoryParseRepair (minSource)
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

theorem placedLo {B R top : ℕ} {m : ℕ → ℕ} {p : ℕ} {t : SignatureArena.Bin} (h : SignatureArena.placed B R top m p t) :
    128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> (rw [SignatureArena.placed] at h;exact ⟨h.1,h.2.1⟩)

theorem solution : NativeParseLevelsGrow.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d top' img high le1 le2 low comp
  have msD : minSource D H ≤ top := img.sourceFloor
  refine ⟨img.directory,le_trans img.sourceFloor le1,fun l hl=>?_⟩
  obtain ⟨en,cap,lim,ht,ext,gap,pl,up,bot,st,dict,tr,rd,ms,fa⟩:=img.levels l hl
  have rowD : rowAt d.mem D l (rows l) := by
    intro i;rw [low _ (by unfold rowAddress;omega) (by unfold rowAddress minSource at *;have := i.2;omega)];exact st i
  have rowEq : d.mem (rowAddress D l)=s.mem (rowAddress D l) :=
    low _ (by unfold rowAddress;omega) (by unfold rowAddress minSource at *;omega)
  have frames : NativeSignatureReachabilityTransport.Frames s.mem d.mem (SignatureProvenance.optional s (rowAddress D l) (xs l)) := by
    intro p hp k hk
    have hlo := high _ p (native_tree_nodes_placed _ _ _ _ s _ _ tr rd dict p hp)
    have hp' : p+13 ≤ top := by
      cases hx : xs l with
      | none => simp [hx,SignatureProvenance.optional] at hp
      | some t =>
        rw [hx] at hp dict
        exact ((native_transport_signature_reachable_records.2.1 _ _ _ _ _ _ dict) p hp).2
    unfold minSource at hlo
    exact low _ (by omega) (by omega)
  have below : ∀ q∈doneAt ops dones l,q < (arenaAt ops arenas l).limit := by
    intro q hq
    obtain ⟨t,plq,_⟩:=tr.1 q hq
    have := placedLo plq;omega
  refine ⟨en,by omega,lim,ht,ext,gap,pl,up,bot,rowD,
    (native_transport_signature_reachable_records.2.2 _ _ _ _ top' _ _ s d (xs l) dict le_rfl le1 rowEq frames).1,?_,?_,?_,fa⟩
  · exact native_transport_query_measured_health _ _ (minSource D H) top top' _ s d tr le1 cap
      (fun p hp=>high _ p hp) (fun c h1 h2=>low c (by unfold minSource at h1;omega) h2)
      (fun p hp k hk=>comp l hl p hp k (by omega))
  · cases hx : xs l with
    | none => trivial
    | some t => rw [hx] at rd;simp only [NativeMeasuredSplice.rootReady] at rd ⊢;rw [rowEq];exact rd
  · exact native_lookup_ready_frame _ _ top s.mem d.mem _ _ _ tr rd ms rowEq
      (fun q hq k hk=>comp l hl q (below q hq) k hk)
