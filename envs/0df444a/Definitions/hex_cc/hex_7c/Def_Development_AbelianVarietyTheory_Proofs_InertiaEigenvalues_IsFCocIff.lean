-- Prove2me | Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:49:44.959845+00:00
-- url     : https://prove2.me/theorems/cc7cb1e9-8b4b-5974-b6e9-890061368b2f
-- title:
--   Is FCoc Iff
-- statement:
--   Definitions and structural lemmas for Is FCoc Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFCocIff.lean

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.ResSel
namespace GlobalTheory.ResDual
def CupCob {Γ k M M' : Type} [Group Γ] [TopologicalSpace Γ] [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] (χ : Γ → k) (ρ' : Representation k Γ M') (P : M →ₗ[k] M' →ₗ[k] k) (x : Γ → M) (y : Γ → M') : Prop :=
  ∃ f : Γ → k, IsLocallyConstant f ∧ ∀ g h, P (x g) (ρ' g (y h)) = χ g * f h - f (g * h) + f g
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
def IsFCoc {r : ℕ} (ρ : GE N →* GL (Fin r) (X.O0 i)) (y : ↥(DecV N v) → Fin r → X.O0 i) : Prop :=
  (fun g a => (bkP.br i v hv).toLL (y ((bkP.br i v hv).e.symm g) a)) ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (PDv bkP i v hv) (repV bkP i v hv ρ)
variable {bkP i v hv}
end GlobalTheory.ResDual


