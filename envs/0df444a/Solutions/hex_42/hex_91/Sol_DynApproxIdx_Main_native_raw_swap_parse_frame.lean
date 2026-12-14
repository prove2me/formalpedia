-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_swap_parse_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:46:13.934467+00:00
-- url     : https://prove2.me/submissions/4c0a7030-547e-4f8a-81d0-ea3c310d8c5e

import Definitions.hex_b4.hex_ca.Def_DynApproxIdx_Main_NativeRawSwapParseFrame
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRawSwapParseFrame
open DynApproxIdx.Main.NativeRawHeaderSwap (Swapped fields)
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor)
open DynApproxIdx.Main.FixedScaleController (rowAddress rowAt directory observe)
open DynApproxIdx.Main.DirectoryParseRepair (minSource)
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

private theorem placedLo {B R top : ℕ} {m : ℕ → ℕ} {p : ℕ} {t : SignatureArena.Bin} (h : SignatureArena.placed B R top m p t) :
    128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> (rw [SignatureArena.placed] at h;exact ⟨h.1,h.2.1⟩)

private theorem parseFrame : NativeRawSwapParseFrame.Frame := by
  intro ops arenas D H start top U rows xs dones decs names s d parse high low source comp
  obtain ⟨⟨img, sound⟩, labels⟩ := parse
  refine ⟨⟨?_, sound⟩, labels⟩
  refine ⟨img.directory,img.sourceFloor,fun l hl=>?_⟩
  obtain ⟨en,cap,lim,ht,ext,gap,pl,up,bot,st,dict,tr,rd,ms,fa⟩:=img.levels l hl
  have rowD : rowAt d.mem D l (rows l) := by
    intro i;rw [low _ (by unfold rowAddress;omega) (by unfold rowAddress;have := i.2;omega)];exact st i
  have rowEq : d.mem (rowAddress D l)=s.mem (rowAddress D l) :=
    low _ (by unfold rowAddress;omega) (by unfold rowAddress;omega)
  have frames : NativeSignatureReachabilityTransport.Frames s.mem d.mem (SignatureProvenance.optional s (rowAddress D l) (xs l)) := by
    intro p hp k hk
    have hlo := high _ p (native_tree_nodes_placed _ _ _ _ s _ _ tr rd dict p hp)
    have hp' : p+13 ≤ top := by
      cases hx : xs l with
      | none => simp [hx,SignatureProvenance.optional] at hp
      | some t =>
        rw [hx] at hp dict
        exact ((native_transport_signature_reachable_records.2.1 _ _ _ _ _ _ dict) p hp).2
    exact source _ (by omega) (by omega)
  have below : ∀ q∈doneAt ops dones l,q < (arenaAt ops arenas l).limit := by
    intro q hq
    obtain ⟨t,plq,_⟩:=tr.1 q hq
    have := placedLo plq;omega
  refine ⟨en,cap,lim,ht,ext,gap,pl,up,bot,rowD,
    (native_transport_signature_reachable_records.2.2 _ _ _ _ _ _ _ s d (xs l) dict le_rfl le_rfl rowEq frames).1,?_,?_,?_,fa⟩
  · exact native_transport_query_measured_health _ _ start top top _ s d tr le_rfl cap
      (fun p hp=>high _ p hp) source
      (fun p hp k hk=>comp l hl p hp k (by omega))
  · cases hx : xs l with
    | none => trivial
    | some t => rw [hx] at rd;simp only [NativeMeasuredSplice.rootReady] at rd ⊢;rw [rowEq];exact rd
  · exact native_lookup_ready_frame _ _ top s.mem d.mem _ _ _ tr rd ms rowEq
      (fun q hq k hk=>comp l hl q (below q hq) k hk)

private theorem outside (U inv top endAt id j : ℕ) (topBound : top ≤ width U)
    (endBound : endAt ≤ width U) (descriptorBound : descriptor U+6 ≤ inv)
    (high : 161 ≤ j) (safe : j < top ∨ inv+id < j) :
    ¬NativeRunRejectedEdit.writes (width U) inv (middle U) (descriptor U) top endAt id j := by
  unfold width at topBound endBound
  unfold descriptor at descriptorBound
  simp [NativeRunRejectedEdit.writes, NativeRawBasePublish.changed, NativeFallbackEditFrame.rootCell,
    NativeFallbackEditFrame.base, FixedScaleController.header, directory, width, middle, descriptor]
  omega

private theorem acrossEdit : NativeRawSwapParseFrame.AcrossEdit := by
  intro ops arenas H start top U rows xs dones decs names w rawU inv rawTop endAt id
    s u v d image high positive startLo free topBound endBound descriptorBound
    sources companions first edit second
  have len : fields.length = 15 := rfl
  have baseEq : NativeRawHeaderSwap.base H = 160 + 5*H := rfl
  have startEq : minSource directory H = 160+5*H+32 := rfl
  have untouched (j : ℕ) (lo : 161 ≤ j) (safe : j < rawTop ∨ inv+id < j) :
      v.mem j = u.mem j :=
    edit j lo (outside _ _ _ _ _ _ topBound endBound descriptorBound lo safe)
  have restored (i : ℕ) (hi : i < fields.length) : d.mem fields[i] = s.mem fields[i] := by
    rw [second.active i hi, untouched _ (by omega) (.inl (by omega)), first.saved i hi]
  have kept (j : ℕ) (lo : 161 ≤ j)
      (skip : j < NativeRawHeaderSwap.base H ∨ NativeRawHeaderSwap.base H+fields.length ≤ j)
      (safe : j < rawTop ∨ inv+id < j) : d.mem j = s.mem j := by
    have maxField : ∀ i ∈ fields, i ≤ 160 := by decide
    have notField : j ∉ fields := fun mem => by have := maxField j mem; omega
    exact (second.frame j notField skip (by omega)).trans
      ((untouched j lo safe).trans (first.frame j notField skip (by omega)))
  have liveRecords (j : ℕ) (lo : start ≤ j) (hi : j < top) : d.mem j = s.mem j := by
    unfold Isolated at sources
    exact kept j (by omega) (.inr (by omega)) (by omega)
  refine ⟨restored, second.saved, liveRecords, parseFrame ops arenas directory H start top U rows xs
    dones decs names (observe s) (observe d) image high ?_
    (fun j lo hi => congrArg BitVec.toNat (liveRecords j lo hi)) ?_⟩
  · intro j lo hi
    change (d.mem j).toNat = (s.mem j).toNat
    apply congrArg BitVec.toNat
    by_cases root : j = directory
    · subst j
      exact restored 14 (by decide)
    · unfold directory at lo hi root
      exact kept j (by omega) (.inl (by omega)) (.inl (by omega))
  · intro l hl q hq i hi
    let a := arenaAt ops arenas l
    have info := image.1.1.levels l hl
    have compLow : minSource directory H ≤ a.C :=
      image.1.1.sourceFloor.trans (info.2.1.trans info.1.2.2.1)
    have isolated : a.C+32*a.limit ≤ rawTop ∨ inv+id < a.C := companions l hl
    change q < a.limit at hq
    exact congrArg BitVec.toNat (kept (a.C+32*q+i) (by omega) (.inr (by omega)) (by omega))

theorem solution : NativeRawSwapParseFrame.Spec := ⟨parseFrame, acrossEdit⟩
