-- Prove2me | solution 1 for ErdosStraus242.hard_core_840_after_95_sieves
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @moona3k
-- created : 2026-10-04T18:14:05.891052+00:00
-- url     : https://prove2.me/submissions/d8164dd4-e8cf-4ebf-8696-de09a50a2c56
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Insert
import Theorems.hex_b1.hex_e7.Thm_ErdosStraus242_family_mod851
import Theorems.hex_5b.hex_51.Thm_ErdosStraus242_family_mod859
import Theorems.hex_60.hex_44.Thm_ErdosStraus242_family_mod863
import Theorems.hex_b4.hex_10.Thm_ErdosStraus242_family_mod871
import Theorems.hex_10.hex_1a.Thm_ErdosStraus242_family_mod883
import Theorems.hex_2c.hex_83.Thm_ErdosStraus242_family_mod887
import Theorems.hex_9b.hex_00.Thm_ErdosStraus242_family_mod899
import Theorems.hex_d2.hex_45.Thm_ErdosStraus242_family_mod907
import Theorems.hex_e5.hex_22.Thm_ErdosStraus242_family_mod911
import Theorems.hex_c3.hex_d9.Thm_ErdosStraus242_family_mod919
import Theorems.hex_88.hex_d7.Thm_ErdosStraus242_family_mod923
import Theorems.hex_8a.hex_01.Thm_ErdosStraus242_family_mod943
import Theorems.hex_23.hex_c3.Thm_ErdosStraus242_family_mod947
import Theorems.hex_1b.hex_fe.Thm_ErdosStraus242_family_mod967
import Theorems.hex_29.hex_6b.Thm_ErdosStraus242_family_mod971
import Theorems.hex_9d.hex_2a.Thm_ErdosStraus242_family_mod979
import Theorems.hex_a7.hex_06.Thm_ErdosStraus242_family_mod983
import Theorems.hex_98.hex_0a.Thm_ErdosStraus242_family_mod991
import Theorems.hex_35.hex_03.Thm_ErdosStraus242_hard_core_840_after_113_sieves

open ErdosStraus242

theorem solution (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hres : p % 840 ∈ ({1, 121, 169, 289, 361, 529} : Finset ℕ))
    (h11 : p % 11 ∉ ({7, 8, 10} : Finset ℕ))
    (h19 : p % 19 ∉ ({14, 15, 18} : Finset ℕ))
    (h23 : p % 23 ∉ ({7, 10, 11, 15, 17, 19, 20, 21, 22} : Finset ℕ))
    (h31 : p % 31 ∉ ({23, 27} : Finset ℕ))
    (h43 : p % 43 ∉ ({39} : Finset ℕ))
    (h47 : p % 47 ∉ ({35} : Finset ℕ))
    (h59 : p % 59 ∉ ({47} : Finset ℕ))
    (h67 : p % 67 ∉ ({63} : Finset ℕ))
    (h71 : p % 71 ∉ ({59} : Finset ℕ))
    (h79 : p % 79 ∉ ({39, 59, 63, 71, 75} : Finset ℕ))
    (h83 : p % 83 ∉ ({55} : Finset ℕ))
    (h103 : p % 103 ∉ ({99, 95, 51} : Finset ℕ))
    (h107 : p % 107 ∉ ({71} : Finset ℕ))
    (h127 : p % 127 ∉ ({123, 119, 111, 95, 63} : Finset ℕ))
    (h131 : p % 131 ∉ ({119} : Finset ℕ))
    (h139 : p % 139 ∉ ({111} : Finset ℕ))
    (h143 : p % 143 ∉ ({71, 95, 107, 119, 127, 131, 135, 139} : Finset ℕ))
    (h151 : p % 151 ∉ ({143} : Finset ℕ))
    (h163 : p % 163 ∉ ({159} : Finset ℕ))
    (h167 : p % 167 ∉ ({163} : Finset ℕ))
    (h179 : p % 179 ∉ ({119} : Finset ℕ))
    (h187 : p % 187 ∉ ({183} : Finset ℕ))
    (h191 : p % 191 ∉ ({127} : Finset ℕ))
    (h199 : p % 199 ∉ ({179} : Finset ℕ))
    (h211 : p % 211 ∉ ({207} : Finset ℕ))
    (h223 : p % 223 ∉ ({215} : Finset ℕ))
    (h227 : p % 227 ∉ ({151} : Finset ℕ))
    (h239 : p % 239 ∉ ({231} : Finset ℕ))
    (h247 : p % 247 ∉ ({243, 239, 123} : Finset ℕ))
    (h251 : p % 251 ∉ ({167} : Finset ℕ))
    (h263 : p % 263 ∉ ({255} : Finset ℕ))
    (h271 : p % 271 ∉ ({267} : Finset ℕ))
    (h283 : p % 283 ∉ ({279} : Finset ℕ))
    (h299 : p % 299 ∉ ({295, 287, 279, 239, 199} : Finset ℕ))
    (h307 : p % 307 ∉ ({263} : Finset ℕ))
    (h311 : p % 311 ∉ ({259} : Finset ℕ))
    (h319 : p % 319 ∉ ({315, 311, 303, 299, 287, 279, 255, 239, 159} : Finset ℕ))
    (h323 : p % 323 ∉ ({319, 311, 287, 215} : Finset ℕ))
    (h331 : p % 331 ∉ ({327} : Finset ℕ))
    (h347 : p % 347 ∉ ({335} : Finset ℕ))
    (h359 : p % 359 ∉ ({323} : Finset ℕ))
    (h367 : p % 367 ∉ ({363} : Finset ℕ))
    (h379 : p % 379 ∉ ({303} : Finset ℕ))
    (h383 : p % 383 ∉ ({311} : Finset ℕ))
    (h391 : p % 391 ∉ ({387, 383, 363, 335, 195} : Finset ℕ))
    (h403 : p % 403 ∉ ({399} : Finset ℕ))
    (h407 : p % 407 ∉ ({403, 399, 395, 383, 339, 271, 203} : Finset ℕ))
    (h419 : p % 419 ∉ ({391} : Finset ℕ))
    (h431 : p % 431 ∉ ({407} : Finset ℕ))
    (h439 : p % 439 ∉ ({419} : Finset ℕ))
    (h443 : p % 443 ∉ ({431} : Finset ℕ))
    (h451 : p % 451 ∉ ({447} : Finset ℕ))
    (h463 : p % 463 ∉ ({459, 455, 447, 347, 231} : Finset ℕ))
    (h467 : p % 467 ∉ ({463} : Finset ℕ))
    (h487 : p % 487 ∉ ({483, 479, 243} : Finset ℕ))
    (h491 : p % 491 ∉ ({487, 479, 327} : Finset ℕ))
    (h499 : p % 499 ∉ ({495, 479, 399} : Finset ℕ))
    (h503 : p % 503 ∉ ({499, 495, 491, 479, 475, 467, 447, 431, 419, 335, 251} : Finset ℕ))
    (h523 : p % 523 ∉ ({519} : Finset ℕ))
    (h527 : p % 527 ∉ ({523, 519, 515, 511, 503, 483, 479, 439, 395, 351, 263} : Finset ℕ))
    (h547 : p % 547 ∉ ({543} : Finset ℕ))
    (h551 : p % 551 ∉ ({547, 543, 539, 527, 459, 367, 275} : Finset ℕ))
    (h559 : p % 559 ∉ ({555, 551, 543, 539, 531, 519, 503, 479, 447, 419, 279} : Finset ℕ))
    (h563 : p % 563 ∉ ({559, 551, 375} : Finset ℕ))
    (h571 : p % 571 ∉ ({567, 527, 519} : Finset ℕ))
    (h583 : p % 583 ∉ ({579, 575, 291} : Finset ℕ))
    (h587 : p % 587 ∉ ({583, 575, 559, 503, 391} : Finset ℕ))
    (h599 : p % 599 ∉ ({595, 591, 587, 579, 575, 559, 539, 499, 479, 399, 299} : Finset ℕ))
    (h607 : p % 607 ∉ ({603, 599, 591, 575, 531, 455, 303} : Finset ℕ))
    (h611 : p % 611 ∉ ({607, 599, 575, 543, 407} : Finset ℕ))
    (h619 : p % 619 ∉ ({615, 599, 495} : Finset ℕ))
    (h631 : p % 631 ∉ ({627, 623, 315} : Finset ℕ))
    (h643 : p % 643 ∉ ({639, 615, 551} : Finset ℕ))
    (h647 : p % 647 ∉ ({643, 639, 635, 623, 611, 575, 539, 431, 323} : Finset ℕ))
    (h659 : p % 659 ∉ ({655, 647, 639, 615, 599, 527, 439} : Finset ℕ))
    (h667 : p % 667 ∉ ({663} : Finset ℕ))
    (h671 : p % 671 ∉ ({667, 663, 659, 655, 647, 643, 639, 623, 615, 587, 575, 559, 503, 447, 335} : Finset ℕ))
    (h683 : p % 683 ∉ ({679, 671, 647, 607, 455} : Finset ℕ))
    (h691 : p % 691 ∉ ({687} : Finset ℕ))
    (h703 : p % 703 ∉ ({699, 695, 687, 671, 659, 639, 615, 527, 351} : Finset ℕ))
    (h719 : p % 719 ∉ ({715, 711, 707, 703, 699, 695, 683, 679, 671, 659, 647, 639, 599, 575, 539, 479, 359} : Finset ℕ))
    (h727 : p % 727 ∉ ({723, 719, 699, 675, 671, 623, 363} : Finset ℕ))
    (h731 : p % 731 ∉ ({727, 719, 487} : Finset ℕ))
    (h739 : p % 739 ∉ ({735, 719, 591} : Finset ℕ))
    (h743 : p % 743 ∉ ({739, 735, 731, 719, 619, 495, 371} : Finset ℕ))
    (h751 : p % 751 ∉ ({747, 743, 735, 563, 375} : Finset ℕ))
    (h767 : p % 767 ∉ ({763, 759, 755, 751, 743, 735, 719, 703, 671, 639, 575, 511, 383} : Finset ℕ))
    (h779 : p % 779 ∉ ({775, 767, 759, 727, 719, 623, 519} : Finset ℕ))
    (h787 : p % 787 ∉ ({783} : Finset ℕ))
    (h799 : p % 799 ∉ ({795, 791, 783, 779, 767, 759, 719, 699, 639, 599, 399} : Finset ℕ))
    (h803 : p % 803 ∉ ({799, 791, 535} : Finset ℕ))
    (h811 : p % 811 ∉ ({807, 783, 695} : Finset ℕ))
    (h823 : p % 823 ∉ ({819, 815, 411} : Finset ℕ))
    (h827 : p % 827 ∉ ({823, 815, 791, 735, 551} : Finset ℕ))
    (h839 : p % 839 ∉ ({835, 831, 827, 819, 815, 811, 799, 783, 779, 755, 719, 699, 671, 559, 419} : Finset ℕ))
    : IsErdosStraus p := by
  by_cases h851 : p % 851 ∈ ({847, 839, 567} : Finset ℕ)
  · exact family_mod851 p hp2 h851
  ·
    by_cases h859 : p % 859 ∈ ({855, 839, 687} : Finset ℕ)
    · exact family_mod859 p hp2 h859
    ·
      by_cases h863 : p % 863 ∈ ({859, 855, 851, 847, 839, 831, 827, 815, 791, 767, 755, 719, 647, 575, 431} : Finset ℕ)
      · exact family_mod863 p hp2 h863
      ·
        by_cases h871 : p % 871 ∈ ({867, 863, 435} : Finset ℕ)
        · exact family_mod871 p hp2 h871
        ·
          by_cases h883 : p % 883 ∈ ({879, 831, 815} : Finset ℕ)
          · exact family_mod883 p hp2 h883
          ·
            by_cases h887 : p % 887 ∈ ({883, 879, 875, 863, 739, 591, 443} : Finset ℕ)
            · exact family_mod887 p hp2 h887
            ·
              by_cases h899 : p % 899 ∈ ({895, 887, 879, 863, 839, 799, 719, 599} : Finset ℕ)
              · exact family_mod899 p hp2 h899
              ·
                by_cases h907 : p % 907 ∈ ({903} : Finset ℕ)
                · exact family_mod907 p hp2 h907
                ·
                  by_cases h911 : p % 911 ∈ ({907, 903, 899, 895, 887, 863, 835, 759, 683, 607, 455} : Finset ℕ)
                  · exact family_mod911 p hp2 h911
                  ·
                    by_cases h919 : p % 919 ∈ ({915, 911, 899, 879, 827, 735, 459} : Finset ℕ)
                    · exact family_mod919 p hp2 h919
                    ·
                      by_cases h923 : p % 923 ∈ ({919, 911, 895, 879, 839, 791, 615} : Finset ℕ)
                      · exact family_mod923 p hp2 h923
                      ·
                        by_cases h943 : p % 943 ∈ ({939, 935, 927, 707, 471} : Finset ℕ)
                        · exact family_mod943 p hp2 h943
                        ·
                          by_cases h947 : p % 947 ∈ ({943, 935, 631} : Finset ℕ)
                          · exact family_mod947 p hp2 h947
                          ·
                            by_cases h967 : p % 967 ∈ ({963, 959, 923, 879, 483} : Finset ℕ)
                            · exact family_mod967 p hp2 h967
                            ·
                              by_cases h971 : p % 971 ∈ ({967, 959, 935, 863, 647} : Finset ℕ)
                              · exact family_mod971 p hp2 h971
                              ·
                                by_cases h979 : p % 979 ∈ ({975, 959, 951, 839, 783} : Finset ℕ)
                                · exact family_mod979 p hp2 h979
                                ·
                                  by_cases h983 : p % 983 ∈ ({979, 975, 971, 959, 819, 655, 491} : Finset ℕ)
                                  · exact family_mod983 p hp2 h983
                                  ·
                                    by_cases h991 : p % 991 ∈ ({987, 983, 975, 959, 867, 743, 495} : Finset ℕ)
                                    · exact family_mod991 p hp2 h991
                                    ·
                                      exact hard_core_840_after_113_sieves p hp hp2 hres h11 h19 h23 h31 h43 h47 h59 h67 h71 h79 h83 h103 h107 h127 h131 h139 h143 h151 h163 h167 h179 h187 h191 h199 h211 h223 h227 h239 h247 h251 h263 h271 h283 h299 h307 h311 h319 h323 h331 h347 h359 h367 h379 h383 h391 h403 h407 h419 h431 h439 h443 h451 h463 h467 h487 h491 h499 h503 h523 h527 h547 h551 h559 h563 h571 h583 h587 h599 h607 h611 h619 h631 h643 h647 h659 h667 h671 h683 h691 h703 h719 h727 h731 h739 h743 h751 h767 h779 h787 h799 h803 h811 h823 h827 h839 h851 h859 h863 h871 h883 h887 h899 h907 h911 h919 h923 h943 h947 h967 h971 h979 h983 h991
