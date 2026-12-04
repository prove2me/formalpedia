-- Prove2me | Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T19:19:12.997128+00:00
-- url     : https://prove2.me/theorems/ba5c9910-000f-56e6-949d-9301b4649f6a
-- title:
--   Central Prod2
-- statement:
--   Definitions and structural lemmas for Central Prod2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/CentralProd2.lean

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3c.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SwapProducts_SwapProd
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
namespace PositivityTheory.RgUd.Exp
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def FactorIrr : Prop :=
  ∀ (r t : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W), IsSmooth A → IsSmooth B →
    (prod₂ A B).IsIrreducible → A.IsIrreducible ∧ B.IsIrreducible
def Comm2Irr : Prop :=
  ∀ (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N) (hd' : ∑ a, (![y, x] a).1 = N),
    (prodIrr ![x, y] hd).IsIrreducible → (prodIrr ![y, x] hd').IsIrreducible
def MoveLast : Prop :=
  ∀ (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), (prodIrr x hd).IsIrreducible → ∀ j : Fin h,
    ∃ (y : IrrGL k) (hd2 : ∑ a, (![y, x j] a).1 = N), Nonempty ((prodIrr x hd).Equiv (prodIrr ![y, x j] hd2))
def MoveFirst : Prop :=
  ∀ (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), (prodIrr x hd).IsIrreducible → ∀ j : Fin h,
    ∃ (y : IrrGL k) (hd2 : ∑ a, (![x j, y] a).1 = N), Nonempty ((prodIrr x hd).Equiv (prodIrr ![x j, y] hd2))
def ThetaProd : Prop :=
  ∀ (r t : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W), IsSmooth A → IsSmooth B →
    Nonempty (Representation.Equiv ((prod₂ A B).comp (Zc.Cos.thetaW k (r + t)))
      (ind₂ (stdSum (add_comm t r)) (extTensor (B.comp (Zc.Cos.thetaW k t)) (A.comp (Zc.Cos.thetaW k r)))))
def ThetaFacts : Prop :=
  (∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsGeneric π → IsGeneric (π.comp (Zc.Cos.thetaW k N))) ∧
  ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (ω : kˣ →* ℂˣ),
    HasCentralChar π ω → HasCentralChar (π.comp (Zc.Cos.thetaW k N)) ω⁻¹
def CentralProd2 : Prop :=
  ∀ (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N) (ω ω' : kˣ →* ℂˣ), HasCentralChar x.rep ω →
    HasCentralChar y.rep ω' → HasCentralChar (prodIrr ![x, y] hd) (ω * ω')
end PositivityTheory.RgUd.Exp


