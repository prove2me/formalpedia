-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjUnit_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:43.121863+00:00
-- url     : https://prove2.me/submissions/fc18a736-8d2f-424f-a946-3b19a59cb897

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_1d.hex_46.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_res_comp
import Theorems.hex_21.hex_3e.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_map_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution : LeafKumMuSurjUnit := by
  intro q U s hs
  let P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ) := Scheme.Γ ⋙ unitsF
  let η := toSheafify Scheme.etaleTopology P
  let pw : P ⟶ P := Functor.whiskerLeft Scheme.Γ (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powNat q)
  have hsurj : Presheaf.IsLocallySurjective Scheme.etaleTopology η := inferInstance
  have hinj : Presheaf.IsLocallyInjective Scheme.etaleTopology η := inferInstance
  have hS1 : Presheaf.imageSieve η s ∈ Scheme.etaleTopology U := Presheaf.imageSieve_mem Scheme.etaleTopology η (U := op U) s
  have hnat : ∀ {V : Scheme.{0}} (x : P.obj (op V)),
      (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q).hom.app (op V) (η.app (op V) x) = η.app (op V) (pw.app (op V) x) := by
    intro V x
    have h := congrArg (fun m => m.app (op V) x) (toSheafify_naturality Scheme.etaleTopology pw)
    exact h.symm
  have hx : ∀ {V : Scheme.{0}} (f : V ⟶ U) (hf : Presheaf.imageSieve η s f),
      η.app (op V) (pw.app (op V) (Presheaf.localPreimage η s f hf)) = η.app (op V) 0 := by
    intro V f hf
    have h3 : η.app (op V) (Presheaf.localPreimage η s f hf) = Sec.res f s := Presheaf.app_localPreimage η s f hf
    rw [← hnat, h3, map_zero]
    exact (sec_map_res (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q) f s).trans (by rw [hs]; exact map_zero _)
  refine ⟨Sieve.bind (Presheaf.imageSieve η s).arrows
    (fun V f hf => Presheaf.equalizerSieve (F := P) (X := op V) (pw.app (op V) (Presheaf.localPreimage η s f hf)) 0),
    Scheme.etaleTopology.bind_covering hS1 (fun V f hf => Presheaf.equalizerSieve_mem Scheme.etaleTopology η _ _ (hx f hf)), ?_⟩
  rintro W h ⟨V, g, f, hf, hg, rfl⟩
  let x := Presheaf.localPreimage η s f hf
  refine ⟨(P.map g.op x).down.toMul, ?_, ?_⟩
  · have h1 : P.map g.op (pw.app (op V) x) = P.map g.op 0 := hg
    rw [map_zero, ← NatTrans.naturality_apply] at h1
    have h2 := congrArg (fun y => Additive.toMul y.down) h1
    have h4 : Additive.toMul (q • (P.map g.op x).down) = 1 := h2
    rwa [toMul_nsmul] at h4
  · have h3 : η.app (op V) x = Sec.res f s := Presheaf.app_localPreimage η s f hf
    rw [← sec_res_comp Gm g f s, ← h3]
    exact (NatTrans.naturality_apply η g.op x).symm
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
