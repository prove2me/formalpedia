-- Prove2me | Definitions.hex_7e.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_SepOfIso
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_SepOfIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:23:10.250288+00:00
-- url     : https://prove2.me/theorems/7ee726ba-5785-5ecb-83c8-850704f93857
-- title:
--   Sep Of Iso
-- statement:
--   Definitions and structural lemmas for Sep Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/LeafSeparation/SepOfIso.lean

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.RS.Leaf
def LeafIso : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (V : Submodule ℂ (Sm E N)) (w : Pl E)
  (σ : SmIrr (GLw N w)), IsDiscrete V → IsLocCompGL V w σ →
  V ≤ ⨆ f : {f : σ.V →ₗ[ℂ] Sm E N // (∀ v, f v ∈ V) ∧ ∀ g v, f (σ.ρ g v) = finRep E N (locGL E N w g) (f v)},
    LinearMap.range f.1
def SepOfIso : Prop := ∀ (G V : Type) [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (S : Submodule ℂ V) (σ : SmIrr G), (∀ g, ∀ x ∈ S, ρ g x ∈ S) →
  S ≤ ⨆ f : {f : σ.V →ₗ[ℂ] V // (∀ v, f v ∈ S) ∧ ∀ g v, f (σ.ρ g v) = ρ g (f v)}, LinearMap.range f.1 → Sep ρ S σ.ρ
end PositivityTheory.Rg.BcB.F.RS.Leaf


