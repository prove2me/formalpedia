-- Prove2me | Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossNormallyAtOfForallMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossNormallyAtOfForallMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:35:05.782194+00:00
-- url     : https://prove2.me/theorems/983e54c0-5788-5095-923f-e9486d1027e6
-- title:
--   Cross Normally At Of Forall Mem
-- statement:
--   Definitions and structural lemmas for Cross Normally At Of Forall Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossNormallyAtOfForallMem.lean

import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
open GlobalTheory.Discrepancy GlobalTheory.Cartier GlobalTheory.QCoh
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)
def secGerm (y : S.Y) (s : S.L.Sec) : S.Y.presheaf.stalk y :=
  S.Y.presheaf.germ _ y (S.mem_chartAt y) (s.f (S.chartAt y))
def CrossNormallyAt {M : ℕ} (s : Fin M → S.L.Sec) (y : S.Y) : Prop :=
  LinearIndependent (IsLocalRing.ResidueField (S.Y.presheaf.stalk y))
    (fun j : {j : Fin M // S.secGerm y (s j) ∈ IsLocalRing.maximalIdeal (S.Y.presheaf.stalk y)} =>
      ((IsLocalRing.maximalIdeal (S.Y.presheaf.stalk y)).toCotangent ⟨_, j.2⟩ :
        IsLocalRing.CotangentSpace (S.Y.presheaf.stalk y)))
end GlobalTheory.Adelic.LinSys


