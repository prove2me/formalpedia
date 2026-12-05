-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.excisionOpenComplex_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:45:01.437722+00:00
-- url     : https://prove2.me/submissions/cfc40b92-c87d-4dfb-b0b5-0f2e85ee7840

import Mathlib
import Definitions.hex_cc.hex_c6.Def_WeilConjectures_CurveTrace_TraceExcision
import Theorems.hex_a7.hex_3e.Thm_WeilConjectures_Etale_shortExact_of_fibers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.excisionOpenComplex_shortExact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal CoefficientFibre

set_option backward.isDefEq.respectTransparency.types false

variable {Z U U' : Scheme.{0}} (iZ : Z ⟶ U) [IsClosedImmersion iZ] (j' : U' ⟶ U)
  [IsOpenImmersion j'] (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)

section Abelian

/-- The excision sequence is short exact -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf U) :
    (excisionOpenComplex iZ j' hcompl F).ShortExact := by
  haveI := isEmpty_pullback_openClosed iZ j' hcompl
  apply shortExact_of_fibers (isConservative_openClosed j' iZ (openClosed_cover iZ j' hcompl))
  rintro ⟨_, ⟨t⟩⟩
  cases t with
  | inl t =>
    refine ShortComplex.shortExact_of_iso
      ((excisionOpenComplex iZ j' hcompl F).mapNatIso (sheafFiberOpenIso j' iZ t)).symm ?_
    have h₁ : ((excisionOpenComplex iZ j' hcompl F).map (restr j')).ShortExact := by
      have e : (restr j').map ((shriekAdj j').counit.app F) =
          inv ((shriekAdj j').unit.app ((restr j').obj F)) :=
        IsIso.eq_inv_of_hom_inv_id ((shriekAdj j').right_triangle_components F)
      have : IsIso ((excisionOpenComplex iZ j' hcompl F).map (restr j')).f := by
        change IsIso ((restr j').map ((shriekAdj j').counit.app F))
        rw [e]; infer_instance
      have hz : IsZero ((excisionOpenComplex iZ j' hcompl F).map (restr j')).X₃ :=
        isZero_restr_pushforward j' iZ _
      have : Epi ((excisionOpenComplex iZ j' hcompl F).map (restr j')).g := hz.epi _
      refine ⟨?_⟩
      rw [ShortComplex.exact_iff_epi _ (hz.eq_of_tgt _ _)]
      infer_instance
    exact h₁.map_of_exact (sf (Scheme.pointSmallEtale (geomPt _ t)))
  | inr t =>
    have : (smallEtalePullback iZ).IsLeftAdjoint :=
      (smallEtalePullbackPushforwardAdjunction iZ).isLeftAdjoint
    refine ShortComplex.shortExact_of_iso
      ((excisionOpenComplex iZ j' hcompl F).mapNatIso (sheafFiberClosedIso j' iZ t)).symm ?_
    have h₁ : ((excisionOpenComplex iZ j' hcompl F).map (smallEtalePullback iZ)).ShortExact := by
      have : IsIso ((excisionOpenComplex iZ j' hcompl F).map (smallEtalePullback iZ)).g :=
        isIso_pullback_unit iZ F
      have hz : IsZero ((excisionOpenComplex iZ j' hcompl F).map (smallEtalePullback iZ)).X₁ :=
        isZero_pullback_shriek j' iZ _
      have : Mono ((excisionOpenComplex iZ j' hcompl F).map (smallEtalePullback iZ)).f := hz.mono _
      refine ⟨?_⟩
      rw [ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)]
      infer_instance
    exact h₁.map_of_exact (sf (Scheme.pointSmallEtale (geomPt Z t)))

end Abelian

end WeilConjectures.CurveTrace.Trace
end

end
