-- Prove2me | Definitions.hex_47.hex_a0.Def_CVQC_TargetCircuit_6b286d8497
-- name    : CVQC_TargetCircuit_6b286d8497
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:26:40.79977+00:00
-- url     : https://prove2.me/theorems/47a0118e-8596-58aa-8cbf-95cba00f6b2e
-- title:
--   Target Clear Fresh Loaded
-- statement:
--   - **Target Clear Fresh Loaded.** Opening the original selected resources gives exactly the active clear native CCZ product and the unopened normalized member product. The selected member is a physical address corrected by its private order.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetClearFreshLoaded](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFreshLoaded.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearFreshLoaded.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_a2.hex_ab.Def_CVQC_TargetCircuit_9609d416a2



set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose PauliBinary TargetClearResourceComponents
open scoped Classical

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tracks 0 10

/-- Opening the original selected resources gives exactly the active
clear native CCZ product and the unopened normalized member product.
The selected member is a physical address corrected by its private order. -/
private theorem targetClearCCZAux_loaded_of (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    E.symm x = bank → targetClearCCZAux order bank = nativeUseClearResourceTail v split tracks b 0 10 x.1 *
      targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen x.2 := by
  intro chosen selected E hBank
  let active := targetCCZLoadedAuxByGate v split tracks x.1
  let π := Equiv.refl (Positions v)
  let zero : Pad (Positions v) := ⟨0,0⟩
  let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
  let ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
  have hHad (g : Fin 4) (r : Fin 2) :
      A (useBankPacketIndex (.inr (.inl (g,r)))) = ![(active.1 g).1,(active.1 g).2] r :=
    nativeLoadedAux_hadamard v split tracks order b x bank hBank g r
  have hMem (g : Fin 3) (c : Bool) : A ∘ useBankPacketIndex ∘ targetUseMemberPacket g c =
      if c = chosen g then ctrl g ∘ Sum.inl else x.2 g :=
    nativeLoadedAux_member v split tracks order b x bank hBank g c
  have hLower (g : Fin 3) (r : Fin 2) :
      A (useBankPacketIndex (targetUseLowerPacket g r)) = ctrl g (.inr r) :=
    nativeLoadedAux_lower v split tracks order b x bank hBank g r
  let H (g : Fin 4) := nativeUseClearResource v split tracks b (.hadamard g) (active.1 g)
  let C (g : Fin 3) := nativeUseClearResource v split tracks b (.controlled g) (active.2 g)
  let M (member : Bool) (a : GadgetMemberEndpoint 2 → Report v) :=
    indexedCipherColumn π (fun _ => zero) (decoratedRoutedMember member 0 1) a
  let lower (g : Fin 3) := ∏ s : Fin 2, cipherBasis v π zero false (ctrl g (.inr s))
  let fresh (g : Fin 3) := (∏ member : Bool, M member (A ∘ useBankPacketIndex ∘ targetUseMemberPacket g member)) * lower g
  let unopened (g : Fin 3) := M (!(chosen g)) (x.2 g)
  have hOrig : targetClearCCZAux order bank = (∏ g : Fin 4, H g) * ∏ g : Fin 3, fresh g := by
    apply targetClearCCZAux_compactProduct v order bank active.1
      (fun g c => A ∘ useBankPacketIndex ∘ targetUseMemberPacket g c) (fun g s => ctrl g (.inr s))
    · intro g r
      have he := hHad g r
      simpa only [A,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetCCZFreshAuxRole] using he
    · intro g c r
      simp only [A,Function.comp_apply,Equiv.symm_apply_apply,targetUseMemberPacket,Sum.elim_inr,targetCCZFreshAuxRole]
    · intro g r
      have he := hLower g r
      simpa only [A,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetUseLowerPacket,targetCCZFreshAuxRole] using he
  have hActive : nativeUseClearResourceTail v split tracks b 0 10 x.1 = (∏ g : Fin 4, H g) * ∏ g : Fin 3, C g :=
    targetClearResourceTail_product v split tracks b x.1
  have hInactive : targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen x.2 =
      ∏ g : Fin 3, unopened g := rfl
  have hGroup (g : Fin 3) : fresh g = C g * unopened g := by
    let c := chosen g
    have hRight : C g = M c (ctrl g ∘ Sum.inl) * lower g :=
      targetClearControlledResource_product v split tracks b g (active.2 g)
    have hWord : (∏ member : Bool, M member (A ∘ useBankPacketIndex ∘ targetUseMemberPacket g member)) =
        ∏ member : Bool, M member (if member = c then ctrl g ∘ Sum.inl else x.2 g) :=
      Finset.prod_congr rfl fun member _ => congrArg (M member) (hMem g member)
    exact (congrArg (· * lower g) hWord).trans
      ((selectTwoMemberProduct M c (ctrl g ∘ Sum.inl) (x.2 g) (lower g)).trans
        (congrArg (· * unopened g) hRight.symm))
  exact hOrig.trans (targetLoadedAux_mulProducts (∏ g : Fin 4, H g) _ _ fresh C unopened hActive hInactive hGroup)

/-- Opening the original selected resources gives exactly the active
clear native CCZ product and the unopened normalized member product.
The selected member is a physical address corrected by its private order. -/
theorem targetClearCCZAux_loaded (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    targetClearCCZAux order (E.symm x) = nativeUseClearResourceTail v split tracks b 0 10 x.1 *
      targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen x.2 := by
  intro chosen selected E
  exact targetClearCCZAux_loaded_of v split tracks order b x (E.symm x) rfl

end QSampVerif


