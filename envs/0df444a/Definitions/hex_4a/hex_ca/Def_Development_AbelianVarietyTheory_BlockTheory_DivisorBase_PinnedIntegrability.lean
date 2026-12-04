-- Prove2me | Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PinnedIntegrability
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PinnedIntegrability
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:30:05.581155+00:00
-- url     : https://prove2.me/theorems/4aca9485-d020-5d61-82cf-5a0f8372f058
-- title:
--   Pinned Integrability
-- statement:
--   Definitions and structural lemmas for Pinned Integrability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/PinnedIntegrability.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
namespace GlobalTheory.IndefiniteRowSideFullHecke.PinnedIntegrability
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
def integrand (i : Fin D.R.m) (t : T) (f : GA D (Vc D i) → (R.cV i).W) (e : LowT (R.MW i (sg0 D A))) (g : GA D (Wc D i)) :
    GA D (Vc D i) → ℂ :=
  fun h => thetaKO (R.ωP i t) h g (R.ptP i t (R.ioP i e (f h)))
structure Pinned : Prop where
  lev : R.toLevCh.Is A.μ0
  inf : R.models_inf
  vpos : RealDat.models_vpos (D := D)
  cV : R.models_cV
  HV : R.models_HV
  νV : R.models_νV
  BV : R.models_BV
  order : R.models_order
  ωP : R.thP_ωP
  vP : R.thP_vP
  pt_theta : R.thP_pt_theta
  ioP : R.thP_ioP
def IntegrableAll : Prop :=
  ∀ (i : Fin D.R.m) (t : T), ∀ f ∈ LinearMap.range (R.extV i t), ∀ (e : LowT (R.MW i (sg0 D A))) (g : GA D (Wc D i)),
    IntegrableOn (integrand R i t f e g) (R.fdV i t) (R.νV i t)
end
def ThetaIntegrandIntegrable : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks),
    Pinned R → IntegrableAll R
end GlobalTheory.IndefiniteRowSideFullHecke.PinnedIntegrability
end


