-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.count_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:35.834352+00:00
-- url     : https://prove2.me/submissions/6b4c1652-d2aa-40ce-b4d2-b08d23d8c60e

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {F k : Type} [Field F] [Finite F] [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (φ : F →+* k) :
    Finite (F →+* k) ∧ Nat.card F = p ^ Nat.card (F →+* k) := by
  classical
  haveI : CharP F p := φ.charP φ.injective p
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  haveI := Fintype.ofFinite F
  haveI : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let e : (F →ₐ[ZMod p] k) ≃ (F →+* k) :=
    { toFun := fun f => f.toRingHom
      invFun := fun f => { f with
        commutes' := fun r =>
          RingHom.congr_fun (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) F))
            (algebraMap (ZMod p) k)) r }
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card (α := F →ₐ[ZMod p] k), AlgHom.card,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
end PositivityTheory.Xgn.KernelRankAlgebraic
