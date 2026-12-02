-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.Hgt_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:56.073852+00:00
-- url     : https://prove2.me/submissions/9216dd13-41dc-4461-bef3-2c0da4c07148

import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_a9.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightGeneratorLowerBound
import Definitions.hex_d9.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntegralLeOfAeLeAffine
import Definitions.hex_82.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogNormNonneg
import Definitions.hex_89.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDE
import Theorems.hex_60.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_exists_smul_eq
import Theorems.hex_5d.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_AH_smul
import Theorems.hex_c8.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_Hgt_eq_AH
import Theorems.hex_e5.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_primes_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory IsDedekindDomain
  ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (G : WT) (ta ta' : ∀ c, A c)
    (hta : ∀ c, ta c ∈ 𝒜 c G ∧ ta c ≠ 0) (hta' : ∀ c, ta' c ∈ 𝒜 c G ∧ ta' c ≠ 0)
    (hI : d.IntOK G ta) (hI' : d.IntOK G ta') : d.Hgt h G ta = d.Hgt h G ta' := by
  choose a ha hae using fun c => d.exists_smul_eq hd (hta c).1 (hta c).2 (hta' c).1 (hta' c).2
  have he : ta' = fun c => a c • ta c := funext fun c => (hae c).symm
  subst he
  rw [d.Hgt_eq_AH, d.Hgt_eq_AH]
  refine (d.AH_smul hd h _ _ ta a ha (fun c v hv => hd.ord_smul c v hv (a c) (hta c).1 (hta c).2 (ha c))
    (fun c => hd.a3' c (hta c).1 (hta c).2) (fun c => hd.a3' c (hta' c).1 (hta' c).2)
    (fun c => (d.good_primes_properties hd h c).2.2.1 G (ta c) (hta c).1 (hta c).2)
    (fun c P => hd.nrm_smul c P (a c) (hta c).1 (hta c).2 (ha c))
    (fun c P => (hd.nrm_pos c P (hta c).1 (hta c).2).ne') hI hI').symm
end ReciprocityTheory.ChartRestriction.G.T0.Data
