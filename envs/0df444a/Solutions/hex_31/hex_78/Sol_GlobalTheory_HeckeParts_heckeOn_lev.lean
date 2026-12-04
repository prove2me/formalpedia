-- Prove2me | solution 1 for GlobalTheory.HeckeParts.heckeOn_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:34:36.897728+00:00
-- url     : https://prove2.me/submissions/9eed54d5-bf4d-4a96-81ea-e1584c8e9edd

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Theorems.hex_a3.hex_0e.Thm_GlobalTheory_HeckeParts_heckeOn_of_partFull
import Theorems.hex_5e.hex_e0.Thm_GlobalTheory_HeckeParts_lev_of_mem_mult
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_HeckeParts_triv_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem
open Formalism.IndefR.Bridge (IsDC SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
variable {β : GL (Fin V.rank) (EAf D)} {r t : ℕ} {hr : r ≤ V.rank} {Pg : Finset (Pl D.host.E)}
  {χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
variable {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
namespace GlobalTheory.HeckeParts
theorem _root_.solution (hg : GoodPl V β Pg ok pl q Sb) (Q : LevelP Pg r ℂ) {c : Sys D} {T : MMap M}
    (hT : T ∈ partFull θ M (levS V β (datY _ r t 0 hr Pg ∅ Q χ ξ Frm.B))
      (levChi V β (datY _ r t 0 hr Pg ∅ Q χ ξ Frm.B)) Sb c) {P : Pl0} (hP : P ∈ ok) {k : ℕ} (hk : k ≤ V.rank) {α : GA D V}
    (hα : IsHeckeAt V (pl P) k α) {R : Finset (GA D V)}
    (hR : IsDC (levG V β (datY _ r t 0 hr Pg ∅ (LevelP.triv Pg r ℂ) χ ξ Frm.B)) α⁻¹ R) :
    heckeOn M R T = c (pl P) (splitLab V.rank k) • T := by
  obtain ⟨-, h1, -, h2⟩ := hg P hP
  refine heckeOn_of_partFull (h2 _ rfl rfl) (h2 _ rfl rfl) h1 hT (fun v k hk g => ?_) hk hα hR
  rw [lev_of_mem_mult hT.1 v k (triv_le Q k hk).1 g, (triv_le Q k hk).2, one_mul]
end GlobalTheory.HeckeParts
