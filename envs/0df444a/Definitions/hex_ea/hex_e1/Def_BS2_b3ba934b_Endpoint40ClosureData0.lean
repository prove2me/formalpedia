-- Prove2me | Definitions.hex_ea.hex_e1.Def_BS2_b3ba934b_Endpoint40ClosureData0
-- name    : BS2_b3ba934b_Endpoint40ClosureData0
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T06:30:03.013829+00:00
-- url     : https://prove2.me/theorems/eae1f551-7504-4664-b232-bc111de0e3b8
-- title:
--   Sensitivity separation: Endpoint40ClosureData0 (complete source module)
-- statement:
--   Complete Lean source module `Endpoint40ClosureData0` from the two verified sensitivity separation proofs. The module supplies the definitions, auxiliary lemmas, and exact finite certificates used by its dependent modules. All original declarations and proof bodies are retained; only local import module paths are changed for Prove2Me. The final campaign goals are published separately as theorems with submitted solutions.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40ClosureData0.lean; original SHA-256 1f0dcab17becd2072516cf82b2a283dcb31d456105ffdd60879bc8abb94fc6d6; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

/- Untrusted generated closure certificate; all use is through
ClosureCertificate.checked_closure and kernel-checked finite comparisons. -/
import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_58.hex_a7.Def_BS2_b3ba934b_ClosureCertificate

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace ThreeBoundNumeric.Endpoint40
open ThreeBoundFullProfile ClosureCertificate

def f40 (x : ℕ) : Fin 40 := ⟨x%40,Nat.mod_lt x (by decide)⟩
def aRows : NatTable :=
(.branch 410
(.branch 205
(.branch 102
(.branch 51
(.branch 25
(.leaf 0)
(.branch 38
(.leaf 0)
(.branch 44
(.branch 41
(.branch 39
(.leaf 0)
(.branch 40
(.leaf 0)
(.leaf 1)))
(.leaf 1))
(.leaf 1))))
(.branch 76
(.leaf 1)
(.branch 89
(.branch 82
(.branch 79
(.leaf 1)
(.leaf 2))
(.leaf 2))
(.leaf 2))))
(.branch 153
(.branch 127
(.branch 114
(.leaf 2)
(.branch 120
(.branch 117
(.leaf 2)
(.leaf 3))
(.leaf 3)))
(.leaf 3))
(.branch 179
(.branch 166
(.branch 159
(.branch 156
(.branch 154
(.leaf 3)
(.leaf 4))
(.leaf 4))
(.leaf 4))
(.leaf 4))
(.branch 192
(.branch 185
(.leaf 4)
(.branch 188
(.leaf 4)
(.branch 190
(.leaf 4)
(.leaf 5))))
(.leaf 5)))))
(.branch 307
(.branch 256
(.branch 230
(.branch 217
(.leaf 5)
(.branch 223
(.leaf 5)
(.branch 226
(.branch 224
(.leaf 5)
(.branch 225
(.leaf 5)
(.leaf 6)))
(.leaf 6))))
(.leaf 6))
(.branch 281
(.branch 268
(.branch 262
(.branch 259
(.leaf 6)
(.leaf 7))
(.leaf 7))
(.leaf 7))
(.branch 294
(.branch 287
(.leaf 7)
(.branch 290
(.leaf 7)
(.branch 292
(.leaf 7)
(.leaf 8))))
(.leaf 8))))
(.branch 358
(.branch 332
(.branch 319
(.leaf 8)
(.branch 325
(.branch 322
(.leaf 8)
(.branch 323
(.leaf 8)
(.branch 324
(.leaf 8)
(.leaf 9))))
(.leaf 9)))
(.branch 345
(.leaf 9)
(.branch 351
(.leaf 9)
(.branch 354
(.leaf 9)
(.branch 356
(.branch 355
(.leaf 9)
(.leaf 10))
(.leaf 10))))))
(.branch 384
(.leaf 10)
(.branch 397
(.branch 390
(.branch 387
(.branch 385
(.leaf 10)
(.leaf 11))
(.leaf 11))
(.leaf 11))
(.leaf 11))))))
(.branch 615
(.branch 512
(.branch 461
(.branch 435
(.branch 422
(.branch 416
(.branch 413
(.leaf 11)
(.branch 414
(.leaf 11)
(.leaf 12)))
(.leaf 12))
(.leaf 12))
(.branch 448
(.branch 441
(.leaf 12)
(.branch 444
(.branch 442
(.leaf 12)
(.leaf 13))
(.leaf 13)))
(.leaf 13)))
(.branch 486
(.branch 473
(.branch 467
(.leaf 13)
(.branch 470
(.branch 468
(.leaf 13)
(.branch 469
(.leaf 13)
(.leaf 14)))
(.leaf 14)))
(.leaf 14))
(.branch 499
(.branch 492
(.leaf 14)
(.branch 495
(.leaf 14)
(.leaf 15)))
(.leaf 15))))
(.branch 563
(.branch 537
(.branch 524
(.branch 518
(.leaf 15)
(.branch 521
(.branch 519
(.leaf 15)
(.branch 520
(.leaf 15)
(.leaf 16)))
(.leaf 16)))
(.leaf 16))
(.branch 550
(.branch 543
(.leaf 16)
(.branch 546
(.branch 544
(.leaf 16)
(.leaf 17))
(.leaf 17)))
(.leaf 17)))
(.branch 589
(.branch 576
(.branch 569
(.branch 566
(.leaf 17)
(.branch 567
(.leaf 17)
(.leaf 18)))
(.leaf 18))
(.leaf 18))
(.branch 602
(.leaf 19)
(.branch 608
(.leaf 19)
(.branch 611
(.branch 609
(.leaf 19)
(.branch 610
(.leaf 19)
(.leaf 20)))
(.leaf 20)))))))
(.branch 717
(.branch 666
(.branch 640
(.branch 627
(.leaf 20)
(.branch 633
(.branch 630
(.leaf 20)
(.leaf 21))
(.leaf 21)))
(.branch 653
(.branch 646
(.leaf 21)
(.branch 649
(.leaf 21)
(.leaf 22)))
(.leaf 22)))
(.branch 691
(.branch 678
(.branch 672
(.branch 669
(.branch 667
(.leaf 22)
(.leaf 23))
(.leaf 23))
(.leaf 23))
(.branch 684
(.leaf 23)
(.leaf 24)))
(.branch 704
(.branch 697
(.leaf 24)
(.branch 700
(.leaf 24)
(.leaf 25)))
(.branch 710
(.leaf 25)
(.branch 713
(.leaf 25)
(.branch 715
(.leaf 25)
(.leaf 26)))))))
(.branch 768
(.branch 742
(.branch 729
(.leaf 26)
(.leaf 27))
(.branch 755
(.branch 748
(.leaf 28)
(.branch 751
(.leaf 28)
(.branch 753
(.leaf 28)
(.branch 754
(.leaf 28)
(.leaf 29)))))
(.branch 761
(.leaf 29)
(.branch 764
(.leaf 29)
(.branch 766
(.branch 765
(.leaf 29)
(.leaf 30))
(.leaf 30))))))
(.branch 794
(.branch 781
(.branch 774
(.leaf 30)
(.branch 777
(.branch 775
(.leaf 30)
(.leaf 31))
(.leaf 31)))
(.branch 787
(.branch 784
(.leaf 31)
(.leaf 32))
(.branch 790
(.leaf 32)
(.branch 792
(.leaf 32)
(.leaf 33)))))
(.branch 807
(.branch 800
(.branch 797
(.leaf 33)
(.branch 798
(.leaf 33)
(.branch 799
(.leaf 33)
(.leaf 34))))
(.branch 803
(.leaf 34)
(.branch 805
(.leaf 34)
(.leaf 35))))
(.branch 813
(.branch 810
(.leaf 35)
(.leaf 36))
(.branch 816
(.branch 814
(.leaf 36)
(.leaf 37))
(.branch 818
(.branch 817
(.leaf 37)
(.leaf 38))
(.branch 819
(.leaf 38)
(.leaf 39)))))))))))

def mRows : NatTable :=
(.branch 390
(.branch 195
(.branch 97
(.branch 48
(.branch 24
(.branch 12
(.branch 6
(.branch 3
(.branch 1
(.leaf 0)
(.leaf 1))
(.leaf 2))
(.branch 9
(.leaf 3)
(.branch 10
(.leaf 3)
(.leaf 4))))
(.branch 18
(.branch 15
(.leaf 4)
(.leaf 5))
(.branch 21
(.leaf 5)
(.leaf 6))))
(.branch 36
(.branch 30
(.branch 27
(.leaf 6)
(.branch 28
(.leaf 6)
(.leaf 7)))
(.leaf 7))
(.branch 42
(.leaf 8)
(.branch 45
(.leaf 8)
(.leaf 9)))))
(.branch 72
(.branch 60
(.branch 54
(.leaf 9)
(.branch 57
(.branch 55
(.leaf 9)
(.leaf 10))
(.leaf 10)))
(.branch 66
(.leaf 10)
(.leaf 11)))
(.branch 84
(.branch 78
(.leaf 11)
(.leaf 12))
(.branch 90
(.leaf 12)
(.branch 93
(.branch 91
(.leaf 12)
(.leaf 13))
(.leaf 13))))))
(.branch 146
(.branch 121
(.branch 109
(.branch 103
(.leaf 13)
(.branch 106
(.branch 104
(.leaf 13)
(.branch 105
(.leaf 13)
(.leaf 14)))
(.leaf 14)))
(.branch 115
(.leaf 14)
(.branch 118
(.leaf 14)
(.branch 119
(.leaf 14)
(.branch 120
(.leaf 14)
(.leaf 15))))))
(.branch 133
(.leaf 15)
(.branch 139
(.branch 136
(.leaf 15)
(.leaf 16))
(.leaf 16))))
(.branch 170
(.branch 158
(.branch 152
(.leaf 16)
(.branch 155
(.branch 153
(.leaf 16)
(.leaf 17))
(.leaf 17)))
(.leaf 17))
(.branch 182
(.branch 176
(.branch 173
(.branch 171
(.leaf 17)
(.leaf 18))
(.leaf 18))
(.leaf 18))
(.branch 188
(.leaf 18)
(.branch 191
(.branch 189
(.leaf 18)
(.branch 190
(.leaf 18)
(.leaf 19)))
(.leaf 19)))))))
(.branch 292
(.branch 243
(.branch 219
(.branch 207
(.leaf 19)
(.branch 213
(.branch 210
(.leaf 19)
(.leaf 20))
(.leaf 20)))
(.branch 231
(.leaf 20)
(.leaf 21)))
(.branch 267
(.branch 255
(.branch 249
(.leaf 21)
(.branch 252
(.leaf 21)
(.branch 253
(.leaf 21)
(.leaf 22))))
(.leaf 22))
(.branch 279
(.branch 273
(.leaf 22)
(.branch 276
(.leaf 22)
(.leaf 23)))
(.leaf 23))))
(.branch 341
(.branch 316
(.branch 304
(.branch 298
(.leaf 23)
(.branch 301
(.branch 299
(.leaf 23)
(.branch 300
(.leaf 23)
(.leaf 24)))
(.leaf 24)))
(.leaf 24))
(.branch 328
(.branch 322
(.leaf 24)
(.branch 325
(.leaf 24)
(.leaf 25)))
(.leaf 25)))
(.branch 365
(.branch 353
(.branch 347
(.leaf 25)
(.branch 350
(.leaf 25)
(.branch 351
(.leaf 25)
(.leaf 26))))
(.leaf 26))
(.branch 377
(.leaf 26)
(.branch 383
(.branch 380
(.branch 378
(.leaf 26)
(.leaf 27))
(.leaf 27))
(.leaf 27)))))))
(.branch 585
(.branch 487
(.branch 438
(.branch 414
(.branch 402
(.leaf 27)
(.branch 408
(.branch 405
(.leaf 27)
(.branch 406
(.leaf 27)
(.leaf 28)))
(.leaf 28)))
(.branch 426
(.leaf 28)
(.branch 432
(.leaf 28)
(.branch 435
(.leaf 28)
(.leaf 29)))))
(.branch 462
(.leaf 29)
(.branch 474
(.branch 468
(.branch 465
(.leaf 29)
(.leaf 30))
(.leaf 30))
(.leaf 30))))
(.branch 536
(.branch 511
(.branch 499
(.branch 493
(.leaf 30)
(.branch 496
(.leaf 30)
(.leaf 31)))
(.leaf 31))
(.branch 523
(.leaf 31)
(.branch 529
(.branch 526
(.leaf 31)
(.branch 527
(.leaf 31)
(.branch 528
(.leaf 31)
(.leaf 32))))
(.leaf 32))))
(.branch 560
(.leaf 32)
(.branch 572
(.branch 566
(.branch 563
(.branch 561
(.leaf 32)
(.leaf 33))
(.leaf 33))
(.leaf 33))
(.leaf 33)))))
(.branch 682
(.branch 633
(.branch 609
(.branch 597
(.branch 591
(.leaf 33)
(.branch 594
(.leaf 33)
(.branch 595
(.leaf 33)
(.leaf 34))))
(.leaf 34))
(.branch 621
(.leaf 34)
(.branch 627
(.leaf 34)
(.branch 630
(.leaf 34)
(.leaf 35)))))
(.branch 657
(.leaf 35)
(.branch 669
(.branch 663
(.leaf 35)
(.branch 666
(.leaf 35)
(.leaf 36)))
(.leaf 36))))
(.branch 731
(.branch 706
(.branch 694
(.leaf 36)
(.branch 700
(.leaf 36)
(.branch 703
(.leaf 36)
(.leaf 37))))
(.leaf 37))
(.branch 755
(.branch 743
(.branch 737
(.leaf 37)
(.branch 740
(.leaf 37)
(.branch 741
(.leaf 37)
(.leaf 38))))
(.leaf 38))
(.leaf 38))))))

def pRows : NatTable :=
(.branch 390
(.branch 195
(.branch 97
(.branch 48
(.branch 24
(.leaf 0)
(.branch 36
(.leaf 0)
(.branch 42
(.branch 39
(.leaf 0)
(.leaf 1))
(.leaf 1))))
(.branch 72
(.leaf 1)
(.branch 84
(.branch 78
(.branch 75
(.leaf 1)
(.branch 76
(.leaf 1)
(.branch 77
(.leaf 1)
(.leaf 2))))
(.leaf 2))
(.leaf 2))))
(.branch 146
(.branch 121
(.branch 109
(.leaf 2)
(.branch 115
(.branch 112
(.leaf 2)
(.branch 113
(.leaf 2)
(.branch 114
(.leaf 2)
(.leaf 3))))
(.leaf 3)))
(.leaf 3))
(.branch 170
(.branch 158
(.branch 152
(.branch 149
(.leaf 3)
(.branch 150
(.leaf 3)
(.leaf 4)))
(.leaf 4))
(.leaf 4))
(.branch 182
(.leaf 4)
(.branch 188
(.branch 185
(.leaf 4)
(.leaf 5))
(.leaf 5))))))
(.branch 292
(.branch 243
(.branch 219
(.leaf 5)
(.leaf 6))
(.branch 267
(.branch 255
(.branch 249
(.leaf 6)
(.branch 252
(.leaf 6)
(.leaf 7)))
(.leaf 7))
(.branch 279
(.leaf 7)
(.branch 285
(.branch 282
(.leaf 7)
(.branch 283
(.leaf 7)
(.branch 284
(.leaf 7)
(.leaf 8))))
(.leaf 8)))))
(.branch 341
(.branch 316
(.branch 304
(.leaf 8)
(.branch 310
(.leaf 8)
(.branch 313
(.leaf 8)
(.branch 314
(.leaf 8)
(.branch 315
(.leaf 8)
(.leaf 9))))))
(.leaf 9))
(.branch 365
(.branch 353
(.branch 347
(.branch 344
(.leaf 9)
(.branch 345
(.leaf 9)
(.leaf 10)))
(.leaf 10))
(.leaf 10))
(.branch 377
(.branch 371
(.leaf 10)
(.branch 374
(.leaf 10)
(.leaf 11)))
(.leaf 11))))))
(.branch 585
(.branch 487
(.branch 438
(.branch 414
(.branch 402
(.leaf 11)
(.leaf 12))
(.branch 426
(.leaf 12)
(.branch 432
(.branch 429
(.leaf 12)
(.leaf 13))
(.leaf 13))))
(.branch 462
(.branch 450
(.leaf 13)
(.branch 456
(.branch 453
(.leaf 13)
(.branch 454
(.leaf 13)
(.branch 455
(.leaf 13)
(.leaf 14))))
(.leaf 14)))
(.branch 474
(.leaf 14)
(.branch 480
(.leaf 14)
(.leaf 15)))))
(.branch 536
(.branch 511
(.branch 499
(.leaf 15)
(.branch 505
(.branch 502
(.leaf 15)
(.branch 503
(.leaf 15)
(.branch 504
(.leaf 15)
(.leaf 16))))
(.leaf 16)))
(.branch 523
(.leaf 16)
(.branch 529
(.branch 526
(.leaf 16)
(.branch 527
(.leaf 16)
(.leaf 17)))
(.leaf 17))))
(.branch 560
(.branch 548
(.leaf 17)
(.branch 554
(.branch 551
(.branch 549
(.leaf 17)
(.leaf 18))
(.leaf 18))
(.leaf 18)))
(.branch 572
(.branch 566
(.leaf 18)
(.branch 569
(.leaf 18)
(.branch 570
(.leaf 18)
(.leaf 19))))
(.leaf 19)))))
(.branch 682
(.branch 633
(.branch 609
(.branch 597
(.branch 591
(.branch 588
(.leaf 19)
(.branch 589
(.leaf 19)
(.branch 590
(.leaf 19)
(.leaf 20))))
(.leaf 20))
(.leaf 20))
(.branch 621
(.leaf 21)
(.branch 627
(.leaf 21)
(.leaf 22))))
(.branch 657
(.branch 645
(.branch 639
(.leaf 22)
(.branch 642
(.leaf 22)
(.branch 643
(.leaf 22)
(.branch 644
(.leaf 22)
(.leaf 23)))))
(.leaf 23))
(.branch 669
(.branch 663
(.branch 660
(.leaf 23)
(.leaf 24))
(.leaf 24))
(.branch 675
(.leaf 24)
(.leaf 25)))))
(.branch 731
(.branch 706
(.branch 694
(.branch 688
(.leaf 25)
(.branch 691
(.branch 689
(.leaf 25)
(.leaf 26))
(.leaf 26)))
(.branch 700
(.leaf 26)
(.branch 703
(.branch 701
(.leaf 26)
(.branch 702
(.leaf 26)
(.leaf 27)))
(.leaf 27))))
(.branch 718
(.branch 712
(.leaf 27)
(.branch 715
(.branch 713
(.leaf 27)
(.branch 714
(.leaf 27)
(.leaf 28)))
(.leaf 28)))
(.branch 724
(.leaf 28)
(.branch 727
(.branch 725
(.leaf 28)
(.leaf 29))
(.leaf 29)))))
(.branch 755
(.branch 743
(.branch 737
(.branch 734
(.leaf 29)
(.branch 735
(.leaf 29)
(.leaf 30)))
(.leaf 30))
(.branch 749
(.branch 746
(.branch 744
(.leaf 30)
(.leaf 31))
(.leaf 31))
(.branch 752
(.leaf 31)
(.leaf 32))))
(.branch 767
(.branch 761
(.branch 758
(.leaf 32)
(.branch 759
(.leaf 32)
(.leaf 33)))
(.branch 764
(.leaf 33)
(.branch 765
(.leaf 33)
(.leaf 34))))
(.branch 773
(.branch 770
(.leaf 34)
(.leaf 35))
(.branch 776
(.branch 774
(.leaf 35)
(.leaf 36))
(.branch 778
(.branch 777
(.leaf 36)
(.leaf 37))
(.branch 779
(.leaf 37)
(.leaf 38)))))))))))

def dRows : NatTable :=
(.branch 5330
(.branch 2665
(.branch 1332
(.branch 666
(.branch 333
(.branch 166
(.branch 83
(.branch 41
(.branch 20
(.leaf 0)
(.branch 30
(.leaf 0)
(.branch 35
(.leaf 0)
(.branch 38
(.leaf 0)
(.branch 39
(.leaf 0)
(.leaf 1))))))
(.leaf 1))
(.branch 124
(.branch 103
(.leaf 1)
(.branch 113
(.leaf 1)
(.branch 118
(.branch 115
(.leaf 1)
(.leaf 2))
(.leaf 2))))
(.leaf 2)))
(.branch 249
(.branch 207
(.leaf 2)
(.branch 228
(.branch 217
(.leaf 2)
(.branch 222
(.leaf 2)
(.branch 225
(.leaf 2)
(.branch 226
(.leaf 2)
(.leaf 3)))))
(.leaf 3)))
(.leaf 3)))
(.branch 499
(.branch 416
(.branch 374
(.branch 353
(.leaf 3)
(.branch 363
(.leaf 3)
(.branch 368
(.leaf 3)
(.branch 371
(.branch 369
(.leaf 3)
(.branch 370
(.leaf 3)
(.leaf 4)))
(.leaf 4)))))
(.leaf 4))
(.leaf 4))
(.branch 582
(.branch 540
(.leaf 4)
(.branch 561
(.branch 550
(.branch 545
(.leaf 4)
(.leaf 5))
(.leaf 5))
(.leaf 5)))
(.leaf 5))))
(.branch 999
(.branch 832
(.branch 749
(.leaf 5)
(.leaf 6))
(.branch 915
(.leaf 6)
(.branch 957
(.leaf 6)
(.branch 978
(.leaf 6)
(.branch 988
(.branch 983
(.branch 980
(.leaf 6)
(.leaf 7))
(.leaf 7))
(.leaf 7))))))
(.branch 1165
(.leaf 7)
(.branch 1248
(.branch 1206
(.leaf 7)
(.branch 1227
(.leaf 7)
(.branch 1237
(.branch 1232
(.leaf 7)
(.branch 1234
(.leaf 7)
(.branch 1235
(.leaf 7)
(.branch 1236
(.leaf 7)
(.leaf 8)))))
(.leaf 8))))
(.leaf 8)))))
(.branch 1998
(.branch 1665
(.branch 1498
(.leaf 8)
(.branch 1581
(.branch 1539
(.branch 1518
(.branch 1508
(.leaf 8)
(.branch 1513
(.leaf 8)
(.branch 1515
(.leaf 8)
(.leaf 9))))
(.leaf 9))
(.leaf 9))
(.leaf 9)))
(.branch 1831
(.branch 1748
(.leaf 9)
(.branch 1789
(.leaf 9)
(.branch 1810
(.leaf 9)
(.branch 1820
(.branch 1815
(.leaf 9)
(.leaf 10))
(.leaf 10)))))
(.leaf 10)))
(.branch 2331
(.branch 2164
(.branch 2081
(.leaf 10)
(.branch 2122
(.leaf 10)
(.branch 2143
(.branch 2132
(.leaf 10)
(.branch 2137
(.branch 2134
(.leaf 10)
(.leaf 11))
(.leaf 11)))
(.leaf 11))))
(.leaf 11))
(.branch 2498
(.branch 2414
(.leaf 11)
(.branch 2456
(.leaf 11)
(.branch 2477
(.branch 2466
(.leaf 11)
(.branch 2471
(.branch 2468
(.leaf 11)
(.branch 2469
(.leaf 11)
(.branch 2470
(.leaf 11)
(.leaf 12))))
(.leaf 12)))
(.leaf 12))))
(.leaf 12)))))
(.branch 3997
(.branch 3331
(.branch 2998
(.branch 2831
(.branch 2748
(.leaf 12)
(.branch 2789
(.leaf 12)
(.branch 2810
(.leaf 12)
(.branch 2820
(.leaf 12)
(.branch 2825
(.branch 2822
(.branch 2821
(.leaf 12)
(.leaf 13))
(.leaf 13))
(.leaf 13))))))
(.leaf 13))
(.branch 3164
(.leaf 13)
(.branch 3247
(.branch 3205
(.branch 3184
(.leaf 13)
(.branch 3194
(.branch 3189
(.branch 3186
(.branch 3185
(.leaf 13)
(.leaf 14))
(.leaf 14))
(.leaf 14))
(.leaf 14)))
(.leaf 14))
(.leaf 14))))
(.branch 3664
(.branch 3497
(.leaf 14)
(.branch 3580
(.branch 3538
(.leaf 14)
(.branch 3559
(.leaf 14)
(.branch 3569
(.branch 3564
(.branch 3561
(.branch 3560
(.leaf 14)
(.leaf 15))
(.leaf 15))
(.leaf 15))
(.leaf 15))))
(.leaf 15)))
(.branch 3830
(.leaf 15)
(.branch 3913
(.leaf 15)
(.branch 3955
(.branch 3934
(.leaf 15)
(.branch 3944
(.leaf 15)
(.leaf 16)))
(.leaf 16))))))
(.branch 4663
(.branch 4330
(.leaf 16)
(.branch 4496
(.branch 4413
(.branch 4371
(.branch 4350
(.branch 4340
(.branch 4335
(.leaf 16)
(.leaf 17))
(.leaf 17))
(.leaf 17))
(.leaf 17))
(.leaf 17))
(.leaf 17)))
(.branch 4996
(.branch 4829
(.branch 4746
(.branch 4704
(.leaf 17)
(.branch 4725
(.leaf 17)
(.branch 4735
(.branch 4730
(.leaf 17)
(.branch 4732
(.branch 4731
(.leaf 17)
(.leaf 18))
(.leaf 18)))
(.leaf 18))))
(.leaf 18))
(.leaf 18))
(.branch 5163
(.branch 5079
(.leaf 18)
(.branch 5121
(.leaf 18)
(.branch 5142
(.branch 5131
(.branch 5126
(.leaf 18)
(.branch 5128
(.leaf 18)
(.branch 5129
(.leaf 18)
(.branch 5130
(.leaf 18)
(.leaf 19)))))
(.leaf 19))
(.leaf 19))))
(.leaf 19))))))
(.branch 7995
(.branch 6662
(.branch 5996
(.branch 5663
(.branch 5496
(.leaf 19)
(.branch 5579
(.branch 5537
(.branch 5516
(.leaf 19)
(.branch 5526
(.leaf 19)
(.branch 5531
(.branch 5528
(.leaf 19)
(.branch 5529
(.leaf 19)
(.branch 5530
(.leaf 19)
(.leaf 20))))
(.leaf 20))))
(.leaf 20))
(.leaf 20)))
(.branch 5829
(.leaf 20)
(.branch 5912
(.leaf 20)
(.branch 5954
(.branch 5933
(.branch 5922
(.leaf 20)
(.branch 5927
(.leaf 20)
(.branch 5930
(.branch 5928
(.leaf 20)
(.branch 5929
(.leaf 20)
(.leaf 21)))
(.leaf 21))))
(.leaf 21))
(.leaf 21)))))
(.branch 6329
(.branch 6162
(.leaf 21)
(.branch 6245
(.leaf 21)
(.branch 6287
(.leaf 21)
(.branch 6308
(.leaf 21)
(.branch 6318
(.leaf 21)
(.branch 6323
(.leaf 21)
(.branch 6326
(.branch 6324
(.leaf 21)
(.branch 6325
(.leaf 21)
(.leaf 22)))
(.leaf 22))))))))
(.leaf 22)))
(.branch 7328
(.branch 6995
(.branch 6828
(.branch 6745
(.branch 6703
(.leaf 22)
(.branch 6724
(.branch 6713
(.leaf 22)
(.branch 6718
(.branch 6715
(.leaf 22)
(.branch 6716
(.leaf 22)
(.leaf 23)))
(.leaf 23)))
(.leaf 23)))
(.leaf 23))
(.leaf 23))
(.branch 7161
(.branch 7078
(.leaf 23)
(.branch 7119
(.branch 7098
(.leaf 23)
(.branch 7108
(.branch 7103
(.branch 7100
(.leaf 23)
(.leaf 24))
(.leaf 24))
(.leaf 24)))
(.leaf 24)))
(.leaf 24)))
(.branch 7661
(.branch 7494
(.branch 7411
(.leaf 24)
(.branch 7452
(.leaf 24)
(.branch 7473
(.leaf 24)
(.branch 7483
(.branch 7478
(.branch 7475
(.leaf 24)
(.leaf 25))
(.leaf 25))
(.leaf 25)))))
(.leaf 25))
(.branch 7828
(.leaf 25)
(.branch 7911
(.branch 7869
(.branch 7848
(.branch 7838
(.leaf 25)
(.branch 7843
(.branch 7840
(.branch 7839
(.leaf 25)
(.leaf 26))
(.leaf 26))
(.leaf 26)))
(.leaf 26))
(.leaf 26))
(.leaf 26))))))
(.branch 9327
(.branch 8661
(.branch 8328
(.branch 8161
(.leaf 26)
(.branch 8244
(.branch 8202
(.branch 8181
(.leaf 26)
(.branch 8191
(.branch 8186
(.leaf 26)
(.branch 8188
(.leaf 26)
(.branch 8189
(.leaf 26)
(.branch 8190
(.leaf 26)
(.leaf 27)))))
(.leaf 27)))
(.leaf 27))
(.leaf 27)))
(.branch 8494
(.leaf 27)
(.branch 8577
(.branch 8535
(.branch 8514
(.leaf 27)
(.branch 8524
(.leaf 27)
(.branch 8529
(.branch 8526
(.leaf 27)
(.leaf 28))
(.leaf 28))))
(.leaf 28))
(.leaf 28))))
(.branch 8994
(.branch 8827
(.leaf 28)
(.branch 8910
(.branch 8868
(.branch 8847
(.branch 8837
(.leaf 28)
(.branch 8842
(.leaf 28)
(.branch 8844
(.leaf 28)
(.branch 8845
(.leaf 28)
(.leaf 29)))))
(.leaf 29))
(.leaf 29))
(.leaf 29)))
(.branch 9160
(.branch 9077
(.leaf 29)
(.branch 9118
(.leaf 29)
(.branch 9139
(.leaf 29)
(.branch 9149
(.branch 9144
(.leaf 29)
(.branch 9146
(.branch 9145
(.leaf 29)
(.leaf 30))
(.leaf 30)))
(.leaf 30)))))
(.leaf 30))))
(.branch 9993
(.branch 9660
(.branch 9493
(.branch 9410
(.leaf 30)
(.branch 9451
(.branch 9430
(.branch 9420
(.leaf 30)
(.branch 9425
(.branch 9422
(.leaf 30)
(.branch 9423
(.leaf 30)
(.branch 9424
(.leaf 30)
(.leaf 31))))
(.leaf 31)))
(.leaf 31))
(.leaf 31)))
(.leaf 31))
(.branch 9826
(.branch 9743
(.branch 9701
(.branch 9680
(.leaf 31)
(.leaf 32))
(.leaf 32))
(.leaf 32))
(.branch 9909
(.leaf 32)
(.branch 9951
(.branch 9930
(.branch 9919
(.branch 9914
(.branch 9911
(.leaf 32)
(.leaf 33))
(.leaf 33))
(.leaf 33))
(.leaf 33))
(.leaf 33)))))
(.branch 10326
(.branch 10159
(.branch 10076
(.leaf 33)
(.branch 10117
(.branch 10096
(.leaf 33)
(.branch 10106
(.leaf 33)
(.branch 10111
(.leaf 33)
(.branch 10114
(.leaf 33)
(.branch 10115
(.leaf 33)
(.leaf 34))))))
(.leaf 34)))
(.branch 10242
(.leaf 34)
(.branch 10284
(.leaf 34)
(.branch 10305
(.branch 10294
(.branch 10289
(.leaf 34)
(.branch 10291
(.branch 10290
(.leaf 34)
(.leaf 35))
(.leaf 35)))
(.leaf 35))
(.leaf 35)))))
(.branch 10493
(.branch 10409
(.leaf 35)
(.branch 10451
(.branch 10430
(.leaf 35)
(.branch 10440
(.branch 10435
(.branch 10432
(.leaf 35)
(.branch 10433
(.leaf 35)
(.branch 10434
(.leaf 35)
(.leaf 36))))
(.leaf 36))
(.leaf 36)))
(.leaf 36)))
(.branch 10576
(.branch 10534
(.leaf 36)
(.branch 10555
(.branch 10544
(.leaf 36)
(.branch 10549
(.branch 10546
(.branch 10545
(.leaf 36)
(.leaf 37))
(.leaf 37))
(.leaf 37)))
(.leaf 37)))
(.branch 10618
(.leaf 37)
(.branch 10639
(.branch 10628
(.branch 10623
(.branch 10620
(.leaf 37)
(.branch 10621
(.leaf 37)
(.leaf 38)))
(.leaf 38))
(.leaf 38))
(.leaf 38))))))))))

def coordOfIndex (k : ℕ) : Coord 40 :=
  if k<820 then
    let i := aRows.get k
    .a (f40 i) (f40 (i+k-aIndex 40 i i))
  else if k<1640 then
    let q := k-820
    let i := aRows.get q
    .b (f40 i) (f40 (i+q-aIndex 40 i i))
  else if k<2420 then
    let q := k-1640
    let j := mRows.get q
    .m (f40 (q-j*(j+1)/2)) (f40 j)
  else if k<3200 then
    let q := k-2420
    let j := pRows.get q
    .p (f40 j) (f40 (j+1+q-j*(79-j)/2))
  else
    let q := k-3200
    let j := dRows.get q
    let start := ((List.range j).map fun z=>(z+1)*(39-z)).sum
    let off := q-start
    .d (f40 (off/(39-j))) (f40 j) (f40 (j+1+off%(39-j)))

def newNodes0 : Table (Node 40) :=
(.branch 14640
(.branch 14250
(.branch 14055
(.branch 13957
(.branch 13908
(.branch 13884
(.branch 13872
(.branch 13866
(.branch 13863
(.branch 13861
(.leaf ⟨(.b 0 38),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 38 (by decide) (by decide)) 859 2381⟩)
(.branch 13862
(.leaf ⟨(.b 0 37),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 37 (by decide) (by decide)) 13860 2343⟩)
(.leaf ⟨(.b 0 36),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 36 (by decide) (by decide)) 13861 2306⟩)))
(.branch 13864
(.leaf ⟨(.b 0 35),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 35 (by decide) (by decide)) 13862 2270⟩)
(.branch 13865
(.leaf ⟨(.b 0 34),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 34 (by decide) (by decide)) 13863 2235⟩)
(.leaf ⟨(.b 0 33),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 33 (by decide) (by decide)) 13864 2201⟩))))
(.branch 13869
(.branch 13867
(.leaf ⟨(.b 0 32),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 32 (by decide) (by decide)) 13865 2168⟩)
(.branch 13868
(.leaf ⟨(.b 0 31),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 31 (by decide) (by decide)) 13866 2136⟩)
(.leaf ⟨(.b 0 30),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 30 (by decide) (by decide)) 13867 2105⟩)))
(.branch 13870
(.leaf ⟨(.b 0 29),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 29 (by decide) (by decide)) 13868 2075⟩)
(.branch 13871
(.leaf ⟨(.b 0 28),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 28 (by decide) (by decide)) 13869 2046⟩)
(.leaf ⟨(.b 0 27),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 27 (by decide) (by decide)) 13870 2018⟩)))))
(.branch 13878
(.branch 13875
(.branch 13873
(.leaf ⟨(.b 0 26),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 26 (by decide) (by decide)) 13871 1991⟩)
(.branch 13874
(.leaf ⟨(.b 0 25),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 25 (by decide) (by decide)) 13872 1965⟩)
(.leaf ⟨(.b 0 24),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 24 (by decide) (by decide)) 13873 1940⟩)))
(.branch 13876
(.leaf ⟨(.b 0 23),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 23 (by decide) (by decide)) 13874 1916⟩)
(.branch 13877
(.leaf ⟨(.b 0 22),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 22 (by decide) (by decide)) 13875 1893⟩)
(.leaf ⟨(.b 0 21),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 21 (by decide) (by decide)) 13876 1871⟩))))
(.branch 13881
(.branch 13879
(.leaf ⟨(.b 0 20),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 20 (by decide) (by decide)) 13877 1850⟩)
(.branch 13880
(.leaf ⟨(.b 0 19),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 19 (by decide) (by decide)) 13878 1830⟩)
(.leaf ⟨(.b 0 18),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 18 (by decide) (by decide)) 13879 1811⟩)))
(.branch 13882
(.leaf ⟨(.b 0 17),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 17 (by decide) (by decide)) 13880 1793⟩)
(.branch 13883
(.leaf ⟨(.b 0 16),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 16 (by decide) (by decide)) 13881 1776⟩)
(.leaf ⟨(.b 0 15),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 15 (by decide) (by decide)) 13882 1760⟩))))))
(.branch 13896
(.branch 13890
(.branch 13887
(.branch 13885
(.leaf ⟨(.b 0 14),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 14 (by decide) (by decide)) 13883 1745⟩)
(.branch 13886
(.leaf ⟨(.b 0 13),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 13 (by decide) (by decide)) 13884 1731⟩)
(.leaf ⟨(.b 0 12),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 12 (by decide) (by decide)) 13885 1718⟩)))
(.branch 13888
(.leaf ⟨(.b 0 11),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 11 (by decide) (by decide)) 13886 1706⟩)
(.branch 13889
(.leaf ⟨(.b 0 10),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 10 (by decide) (by decide)) 13887 1695⟩)
(.leaf ⟨(.b 0 9),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 9 (by decide) (by decide)) 13888 1685⟩))))
(.branch 13893
(.branch 13891
(.leaf ⟨(.b 0 8),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 8 (by decide) (by decide)) 13889 1676⟩)
(.branch 13892
(.leaf ⟨(.b 0 7),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 7 (by decide) (by decide)) 13890 1668⟩)
(.leaf ⟨(.b 0 6),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 6 (by decide) (by decide)) 13891 1661⟩)))
(.branch 13894
(.leaf ⟨(.b 0 5),3639019182690511000000000000000000000000000000000000000000000000000,.step (.bPartition 0 5 (by decide) (by decide)) 13892 1655⟩)
(.branch 13895
(.leaf ⟨(.b 0 4),360671140431707500000000000000000000000000000000000000000000000000000,.step (.bPartition 0 4 (by decide) (by decide)) 13893 1650⟩)
(.leaf ⟨(.b 0 3),360671140431707500000000000000000000000000000000000000000000000000000,.step (.bPartition 0 3 (by decide) (by decide)) 13894 1646⟩)))))
(.branch 13902
(.branch 13899
(.branch 13897
(.leaf ⟨(.b 0 2),360671140431707500000000000000000000000000000000000000000000000000000,.step (.bPartition 0 2 (by decide) (by decide)) 13895 1643⟩)
(.branch 13898
(.leaf ⟨(.b 0 1),363056990504020600000000000000000000000000000000000000000000000000000,.step (.bPartition 0 1 (by decide) (by decide)) 13896 1641⟩)
(.leaf ⟨(.b 0 0),13809546382837261440000000000000000000000000000000000000000000000000000,.step (.bPartition 0 0 (by decide) (by decide)) 13897 1640⟩)))
(.branch 13900
(.leaf ⟨(.b 1 38),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 38 (by decide) (by decide)) 898 2382⟩)
(.branch 13901
(.leaf ⟨(.b 1 37),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 37 (by decide) (by decide)) 13899 2344⟩)
(.leaf ⟨(.b 1 36),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 36 (by decide) (by decide)) 13900 2307⟩))))
(.branch 13905
(.branch 13903
(.leaf ⟨(.b 1 35),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 35 (by decide) (by decide)) 13901 2271⟩)
(.branch 13904
(.leaf ⟨(.b 1 34),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 34 (by decide) (by decide)) 13902 2236⟩)
(.leaf ⟨(.b 1 33),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 33 (by decide) (by decide)) 13903 2202⟩)))
(.branch 13906
(.leaf ⟨(.b 1 32),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 32 (by decide) (by decide)) 13904 2169⟩)
(.branch 13907
(.leaf ⟨(.b 1 31),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 31 (by decide) (by decide)) 13905 2137⟩)
(.leaf ⟨(.b 1 30),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 30 (by decide) (by decide)) 13906 2106⟩)))))))
(.branch 13932
(.branch 13920
(.branch 13914
(.branch 13911
(.branch 13909
(.leaf ⟨(.b 1 29),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 29 (by decide) (by decide)) 13907 2076⟩)
(.branch 13910
(.leaf ⟨(.b 1 28),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 28 (by decide) (by decide)) 13908 2047⟩)
(.leaf ⟨(.b 1 27),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 27 (by decide) (by decide)) 13909 2019⟩)))
(.branch 13912
(.leaf ⟨(.b 1 26),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 26 (by decide) (by decide)) 13910 1992⟩)
(.branch 13913
(.leaf ⟨(.b 1 25),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 25 (by decide) (by decide)) 13911 1966⟩)
(.leaf ⟨(.b 1 24),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 24 (by decide) (by decide)) 13912 1941⟩))))
(.branch 13917
(.branch 13915
(.leaf ⟨(.b 1 23),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 23 (by decide) (by decide)) 13913 1917⟩)
(.branch 13916
(.leaf ⟨(.b 1 22),4527900704804893000000000000000000000000000000000000000000000000000,.step (.bPartition 1 22 (by decide) (by decide)) 13914 1894⟩)
(.leaf ⟨(.b 1 21),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 21 (by decide) (by decide)) 13915 1872⟩)))
(.branch 13918
(.leaf ⟨(.b 1 20),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 20 (by decide) (by decide)) 13916 1851⟩)
(.branch 13919
(.leaf ⟨(.b 1 19),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 19 (by decide) (by decide)) 13917 1831⟩)
(.leaf ⟨(.b 1 18),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 18 (by decide) (by decide)) 13918 1812⟩)))))
(.branch 13926
(.branch 13923
(.branch 13921
(.leaf ⟨(.b 1 17),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 17 (by decide) (by decide)) 13919 1794⟩)
(.branch 13922
(.leaf ⟨(.b 1 16),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 16 (by decide) (by decide)) 13920 1777⟩)
(.leaf ⟨(.b 1 15),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 15 (by decide) (by decide)) 13921 1761⟩)))
(.branch 13924
(.leaf ⟨(.b 1 14),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 14 (by decide) (by decide)) 13922 1746⟩)
(.branch 13925
(.leaf ⟨(.b 1 13),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 13 (by decide) (by decide)) 13923 1732⟩)
(.leaf ⟨(.b 1 12),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 12 (by decide) (by decide)) 13924 1719⟩))))
(.branch 13929
(.branch 13927
(.leaf ⟨(.b 1 11),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 11 (by decide) (by decide)) 13925 1707⟩)
(.branch 13928
(.leaf ⟨(.b 1 10),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 10 (by decide) (by decide)) 13926 1696⟩)
(.leaf ⟨(.b 1 9),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 9 (by decide) (by decide)) 13927 1686⟩)))
(.branch 13930
(.leaf ⟨(.b 1 8),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 8 (by decide) (by decide)) 13928 1677⟩)
(.branch 13931
(.leaf ⟨(.b 1 7),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 7 (by decide) (by decide)) 13929 1669⟩)
(.leaf ⟨(.b 1 6),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 6 (by decide) (by decide)) 13930 1662⟩))))))
(.branch 13944
(.branch 13938
(.branch 13935
(.branch 13933
(.leaf ⟨(.b 1 5),89091273943133180000000000000000000000000000000000000000000000000000,.step (.bPartition 1 5 (by decide) (by decide)) 13931 1656⟩)
(.branch 13934
(.leaf ⟨(.b 1 4),446123395192150200000000000000000000000000000000000000000000000000000,.step (.bPartition 1 4 (by decide) (by decide)) 13932 1651⟩)
(.leaf ⟨(.b 1 3),446123395192150200000000000000000000000000000000000000000000000000000,.step (.bPartition 1 3 (by decide) (by decide)) 13933 1647⟩)))
(.branch 13936
(.leaf ⟨(.b 1 2),446123395192150200000000000000000000000000000000000000000000000000000,.step (.bPartition 1 2 (by decide) (by decide)) 13934 1644⟩)
(.branch 13937
(.leaf ⟨(.b 1 1),14945287527939861021000000000000000000000000000000000000000000000000000,.step (.bPartition 1 1 (by decide) (by decide)) 13935 1642⟩)
(.leaf ⟨(.b 2 38),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 38 (by decide) (by decide)) 936 2383⟩))))
(.branch 13941
(.branch 13939
(.leaf ⟨(.b 2 37),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 37 (by decide) (by decide)) 13937 2345⟩)
(.branch 13940
(.leaf ⟨(.b 2 36),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 36 (by decide) (by decide)) 13938 2308⟩)
(.leaf ⟨(.b 2 35),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 35 (by decide) (by decide)) 13939 2272⟩)))
(.branch 13942
(.leaf ⟨(.b 2 34),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 34 (by decide) (by decide)) 13940 2237⟩)
(.branch 13943
(.leaf ⟨(.b 2 33),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 33 (by decide) (by decide)) 13941 2203⟩)
(.leaf ⟨(.b 2 32),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 32 (by decide) (by decide)) 13942 2170⟩)))))
(.branch 13950
(.branch 13947
(.branch 13945
(.leaf ⟨(.b 2 31),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 31 (by decide) (by decide)) 13943 2138⟩)
(.branch 13946
(.leaf ⟨(.b 2 30),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 30 (by decide) (by decide)) 13944 2107⟩)
(.leaf ⟨(.b 2 29),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 29 (by decide) (by decide)) 13945 2077⟩)))
(.branch 13948
(.leaf ⟨(.b 2 28),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 28 (by decide) (by decide)) 13946 2048⟩)
(.branch 13949
(.leaf ⟨(.b 2 27),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 27 (by decide) (by decide)) 13947 2020⟩)
(.leaf ⟨(.b 2 26),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 26 (by decide) (by decide)) 13948 1993⟩))))
(.branch 13953
(.branch 13951
(.leaf ⟨(.b 2 25),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 25 (by decide) (by decide)) 13949 1967⟩)
(.branch 13952
(.leaf ⟨(.b 2 24),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 24 (by decide) (by decide)) 13950 1942⟩)
(.leaf ⟨(.b 2 23),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 23 (by decide) (by decide)) 13951 1918⟩)))
(.branch 13955
(.branch 13954
(.leaf ⟨(.b 2 22),10011084543936920000000000000000000000000000000000000000000000000000,.step (.bPartition 2 22 (by decide) (by decide)) 13952 1895⟩)
(.leaf ⟨(.b 2 21),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 21 (by decide) (by decide)) 13953 1873⟩))
(.branch 13956
(.leaf ⟨(.b 2 20),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 20 (by decide) (by decide)) 13954 1852⟩)
(.leaf ⟨(.b 2 19),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 19 (by decide) (by decide)) 13955 1832⟩))))))))
(.branch 14006
(.branch 13981
(.branch 13969
(.branch 13963
(.branch 13960
(.branch 13958
(.leaf ⟨(.b 2 18),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 18 (by decide) (by decide)) 13956 1813⟩)
(.branch 13959
(.leaf ⟨(.b 2 17),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 17 (by decide) (by decide)) 13957 1795⟩)
(.leaf ⟨(.b 2 16),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 16 (by decide) (by decide)) 13958 1778⟩)))
(.branch 13961
(.leaf ⟨(.b 2 15),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 15 (by decide) (by decide)) 13959 1762⟩)
(.branch 13962
(.leaf ⟨(.b 2 14),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 14 (by decide) (by decide)) 13960 1747⟩)
(.leaf ⟨(.b 2 13),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 13 (by decide) (by decide)) 13961 1733⟩))))
(.branch 13966
(.branch 13964
(.leaf ⟨(.b 2 12),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 12 (by decide) (by decide)) 13962 1720⟩)
(.branch 13965
(.leaf ⟨(.b 2 11),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 11 (by decide) (by decide)) 13963 1708⟩)
(.leaf ⟨(.b 2 10),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 10 (by decide) (by decide)) 13964 1697⟩)))
(.branch 13967
(.leaf ⟨(.b 2 9),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 9 (by decide) (by decide)) 13965 1687⟩)
(.branch 13968
(.leaf ⟨(.b 2 8),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 8 (by decide) (by decide)) 13966 1678⟩)
(.leaf ⟨(.b 2 7),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 7 (by decide) (by decide)) 13967 1670⟩)))))
(.branch 13975
(.branch 13972
(.branch 13970
(.leaf ⟨(.b 2 6),94574457782265220000000000000000000000000000000000000000000000000000,.step (.bPartition 2 6 (by decide) (by decide)) 13968 1663⟩)
(.branch 13971
(.leaf ⟨(.b 2 5),13466324434846190473000000000000000000000000000000000000000000000000001,.step (.bPartition 2 5 (by decide) (by decide)) 13969 1657⟩)
(.leaf ⟨(.b 2 4),13870643784986340063000000000000000000000000000000000000000000000000000,.step (.bPartition 2 4 (by decide) (by decide)) 13970 1652⟩)))
(.branch 13973
(.leaf ⟨(.b 2 3),13870643784986340063000000000000000000000000000000000000000000000000000,.step (.bPartition 2 3 (by decide) (by decide)) 13971 1648⟩)
(.branch 13974
(.leaf ⟨(.b 2 2),14947969726062178642000000000000000000000000000000000000000000000000000,.step (.bPartition 2 2 (by decide) (by decide)) 13972 1645⟩)
(.leaf ⟨(.b 3 38),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 38 (by decide) (by decide)) 973 2384⟩))))
(.branch 13978
(.branch 13976
(.leaf ⟨(.b 3 37),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 37 (by decide) (by decide)) 13974 2346⟩)
(.branch 13977
(.leaf ⟨(.b 3 36),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 36 (by decide) (by decide)) 13975 2309⟩)
(.leaf ⟨(.b 3 35),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 35 (by decide) (by decide)) 13976 2273⟩)))
(.branch 13979
(.leaf ⟨(.b 3 34),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 34 (by decide) (by decide)) 13977 2238⟩)
(.branch 13980
(.leaf ⟨(.b 3 33),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 33 (by decide) (by decide)) 13978 2204⟩)
(.leaf ⟨(.b 3 32),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 32 (by decide) (by decide)) 13979 2171⟩))))))
(.branch 13993
(.branch 13987
(.branch 13984
(.branch 13982
(.leaf ⟨(.b 3 31),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 31 (by decide) (by decide)) 13980 2139⟩)
(.branch 13983
(.leaf ⟨(.b 3 30),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 30 (by decide) (by decide)) 13981 2108⟩)
(.leaf ⟨(.b 3 29),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 29 (by decide) (by decide)) 13982 2078⟩)))
(.branch 13985
(.leaf ⟨(.b 3 28),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 28 (by decide) (by decide)) 13983 2049⟩)
(.branch 13986
(.leaf ⟨(.b 3 27),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 27 (by decide) (by decide)) 13984 2021⟩)
(.leaf ⟨(.b 3 26),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 26 (by decide) (by decide)) 13985 1994⟩))))
(.branch 13990
(.branch 13988
(.leaf ⟨(.b 3 25),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 3 25 (by decide) (by decide)) 13986 1968⟩)
(.branch 13989
(.leaf ⟨(.b 3 24),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 3 24 (by decide) (by decide)) 13987 1943⟩)
(.leaf ⟨(.b 3 23),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 3 23 (by decide) (by decide)) 13988 1919⟩)))
(.branch 13991
(.leaf ⟨(.b 3 22),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 3 22 (by decide) (by decide)) 13989 1896⟩)
(.branch 13992
(.leaf ⟨(.b 3 21),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 21 (by decide) (by decide)) 13990 1874⟩)
(.leaf ⟨(.b 3 20),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 20 (by decide) (by decide)) 13991 1853⟩)))))
(.branch 13999
(.branch 13996
(.branch 13994
(.leaf ⟨(.b 3 19),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 19 (by decide) (by decide)) 13992 1833⟩)
(.branch 13995
(.leaf ⟨(.b 3 18),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 18 (by decide) (by decide)) 13993 1814⟩)
(.leaf ⟨(.b 3 17),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 17 (by decide) (by decide)) 13994 1796⟩)))
(.branch 13997
(.leaf ⟨(.b 3 16),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 16 (by decide) (by decide)) 13995 1779⟩)
(.branch 13998
(.leaf ⟨(.b 3 15),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 15 (by decide) (by decide)) 13996 1763⟩)
(.leaf ⟨(.b 3 14),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 14 (by decide) (by decide)) 13997 1748⟩))))
(.branch 14002
(.branch 14000
(.leaf ⟨(.b 3 13),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 13 (by decide) (by decide)) 13998 1734⟩)
(.branch 14001
(.leaf ⟨(.b 3 12),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 12 (by decide) (by decide)) 13999 1721⟩)
(.leaf ⟨(.b 3 11),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 11 (by decide) (by decide)) 14000 1709⟩)))
(.branch 14004
(.branch 14003
(.leaf ⟨(.b 3 10),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 10 (by decide) (by decide)) 14001 1698⟩)
(.leaf ⟨(.b 3 9),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 9 (by decide) (by decide)) 14002 1688⟩))
(.branch 14005
(.leaf ⟨(.b 3 8),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 8 (by decide) (by decide)) 14003 1679⟩)
(.leaf ⟨(.b 3 7),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 7 (by decide) (by decide)) 14004 1671⟩)))))))
(.branch 14030
(.branch 14018
(.branch 14012
(.branch 14009
(.branch 14007
(.leaf ⟨(.b 3 6),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 6 (by decide) (by decide)) 14005 1664⟩)
(.branch 14008
(.leaf ⟨(.b 3 5),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 3 5 (by decide) (by decide)) 14006 1658⟩)
(.leaf ⟨(.b 3 4),13870643784986340063000000000000000000000000000000000000000000000000000,.step (.bPartition 3 4 (by decide) (by decide)) 14007 1653⟩)))
(.branch 14010
(.leaf ⟨(.b 3 3),13870643784986340063000000000000000000000000000000000000000000000000000,.step (.bPartition 3 3 (by decide) (by decide)) 14008 1649⟩)
(.branch 14011
(.leaf ⟨(.b 4 38),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 38 (by decide) (by decide)) 1009 2385⟩)
(.leaf ⟨(.b 4 37),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 37 (by decide) (by decide)) 14010 2347⟩))))
(.branch 14015
(.branch 14013
(.leaf ⟨(.b 4 36),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 36 (by decide) (by decide)) 14011 2310⟩)
(.branch 14014
(.leaf ⟨(.b 4 35),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 35 (by decide) (by decide)) 14012 2274⟩)
(.leaf ⟨(.b 4 34),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 34 (by decide) (by decide)) 14013 2239⟩)))
(.branch 14016
(.leaf ⟨(.b 4 33),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 33 (by decide) (by decide)) 14014 2205⟩)
(.branch 14017
(.leaf ⟨(.b 4 32),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 32 (by decide) (by decide)) 14015 2172⟩)
(.leaf ⟨(.b 4 31),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 31 (by decide) (by decide)) 14016 2140⟩)))))
(.branch 14024
(.branch 14021
(.branch 14019
(.leaf ⟨(.b 4 30),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 30 (by decide) (by decide)) 14017 2109⟩)
(.branch 14020
(.leaf ⟨(.b 4 29),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 29 (by decide) (by decide)) 14018 2079⟩)
(.leaf ⟨(.b 4 28),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 28 (by decide) (by decide)) 14019 2050⟩)))
(.branch 14022
(.leaf ⟨(.b 4 27),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 27 (by decide) (by decide)) 14020 2022⟩)
(.branch 14023
(.leaf ⟨(.b 4 26),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 26 (by decide) (by decide)) 14021 1995⟩)
(.leaf ⟨(.b 4 25),35905857145701874269000000000000000000000000000000000000000000000000,.step (.bPartition 4 25 (by decide) (by decide)) 14022 1969⟩))))
(.branch 14027
(.branch 14025
(.leaf ⟨(.b 4 24),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 4 24 (by decide) (by decide)) 14023 1944⟩)
(.branch 14026
(.leaf ⟨(.b 4 23),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 4 23 (by decide) (by decide)) 14024 1920⟩)
(.leaf ⟨(.b 4 22),13429048290498994783000000000000000000000000000000000000000000000000000,.step (.bPartition 4 22 (by decide) (by decide)) 14025 1897⟩)))
(.branch 14028
(.leaf ⟨(.b 4 21),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 21 (by decide) (by decide)) 14026 1875⟩)
(.branch 14029
(.leaf ⟨(.b 4 20),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 20 (by decide) (by decide)) 14027 1854⟩)
(.leaf ⟨(.b 4 19),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 19 (by decide) (by decide)) 14028 1834⟩))))))
(.branch 14042
(.branch 14036
(.branch 14033
(.branch 14031
(.leaf ⟨(.b 4 18),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 18 (by decide) (by decide)) 14029 1815⟩)
(.branch 14032
(.leaf ⟨(.b 4 17),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 17 (by decide) (by decide)) 14030 1797⟩)
(.leaf ⟨(.b 4 16),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 16 (by decide) (by decide)) 14031 1780⟩)))
(.branch 14034
(.leaf ⟨(.b 4 15),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 15 (by decide) (by decide)) 14032 1764⟩)
(.branch 14035
(.leaf ⟨(.b 4 14),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 14 (by decide) (by decide)) 14033 1749⟩)
(.leaf ⟨(.b 4 13),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 13 (by decide) (by decide)) 14034 1735⟩))))
(.branch 14039
(.branch 14037
(.leaf ⟨(.b 4 12),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 12 (by decide) (by decide)) 14035 1722⟩)
(.branch 14038
(.leaf ⟨(.b 4 11),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 11 (by decide) (by decide)) 14036 1710⟩)
(.leaf ⟨(.b 4 10),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 10 (by decide) (by decide)) 14037 1699⟩)))
(.branch 14040
(.leaf ⟨(.b 4 9),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 9 (by decide) (by decide)) 14038 1689⟩)
(.branch 14041
(.leaf ⟨(.b 4 8),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 8 (by decide) (by decide)) 14039 1680⟩)
(.leaf ⟨(.b 4 7),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 7 (by decide) (by decide)) 14040 1672⟩)))))
(.branch 14048
(.branch 14045
(.branch 14043
(.leaf ⟨(.b 4 6),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 6 (by decide) (by decide)) 14041 1665⟩)
(.branch 14044
(.leaf ⟨(.b 4 5),13513611663737323083000000000000000000000000000000000000000000000000000,.step (.bPartition 4 5 (by decide) (by decide)) 14042 1659⟩)
(.leaf ⟨(.b 4 4),13870643784986340063000000000000000000000000000000000000000000000000000,.step (.bPartition 4 4 (by decide) (by decide)) 14043 1654⟩)))
(.branch 14046
(.leaf ⟨(.b 5 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 38 (by decide) (by decide)) 1044 2386⟩)
(.branch 14047
(.leaf ⟨(.b 5 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 37 (by decide) (by decide)) 14045 2348⟩)
(.leaf ⟨(.b 5 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 36 (by decide) (by decide)) 14046 2311⟩))))
(.branch 14051
(.branch 14049
(.leaf ⟨(.b 5 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 35 (by decide) (by decide)) 14047 2275⟩)
(.branch 14050
(.leaf ⟨(.b 5 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 34 (by decide) (by decide)) 14048 2240⟩)
(.leaf ⟨(.b 5 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 33 (by decide) (by decide)) 14049 2206⟩)))
(.branch 14053
(.branch 14052
(.leaf ⟨(.b 5 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 32 (by decide) (by decide)) 14050 2173⟩)
(.leaf ⟨(.b 5 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 31 (by decide) (by decide)) 14051 2141⟩))
(.branch 14054
(.leaf ⟨(.b 5 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 30 (by decide) (by decide)) 14052 2110⟩)
(.leaf ⟨(.b 5 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 29 (by decide) (by decide)) 14053 2080⟩)))))))))
(.branch 14152
(.branch 14103
(.branch 14079
(.branch 14067
(.branch 14061
(.branch 14058
(.branch 14056
(.leaf ⟨(.b 5 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 28 (by decide) (by decide)) 14054 2051⟩)
(.branch 14057
(.leaf ⟨(.b 5 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 27 (by decide) (by decide)) 14055 2023⟩)
(.leaf ⟨(.b 5 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 26 (by decide) (by decide)) 14056 1996⟩)))
(.branch 14059
(.leaf ⟨(.b 5 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 5 25 (by decide) (by decide)) 14057 1970⟩)
(.branch 14060
(.leaf ⟨(.b 5 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 5 24 (by decide) (by decide)) 14058 1945⟩)
(.leaf ⟨(.b 5 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 5 23 (by decide) (by decide)) 14059 1921⟩))))
(.branch 14064
(.branch 14062
(.leaf ⟨(.b 5 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 5 22 (by decide) (by decide)) 14060 1898⟩)
(.branch 14063
(.leaf ⟨(.b 5 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 21 (by decide) (by decide)) 14061 1876⟩)
(.leaf ⟨(.b 5 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 20 (by decide) (by decide)) 14062 1855⟩)))
(.branch 14065
(.leaf ⟨(.b 5 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 19 (by decide) (by decide)) 14063 1835⟩)
(.branch 14066
(.leaf ⟨(.b 5 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 18 (by decide) (by decide)) 14064 1816⟩)
(.leaf ⟨(.b 5 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 17 (by decide) (by decide)) 14065 1798⟩)))))
(.branch 14073
(.branch 14070
(.branch 14068
(.leaf ⟨(.b 5 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 16 (by decide) (by decide)) 14066 1781⟩)
(.branch 14069
(.leaf ⟨(.b 5 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 15 (by decide) (by decide)) 14067 1765⟩)
(.leaf ⟨(.b 5 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 14 (by decide) (by decide)) 14068 1750⟩)))
(.branch 14071
(.leaf ⟨(.b 5 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 13 (by decide) (by decide)) 14069 1736⟩)
(.branch 14072
(.leaf ⟨(.b 5 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 12 (by decide) (by decide)) 14070 1723⟩)
(.leaf ⟨(.b 5 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 11 (by decide) (by decide)) 14071 1711⟩))))
(.branch 14076
(.branch 14074
(.leaf ⟨(.b 5 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 10 (by decide) (by decide)) 14072 1700⟩)
(.branch 14075
(.leaf ⟨(.b 5 9),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 9 (by decide) (by decide)) 14073 1690⟩)
(.leaf ⟨(.b 5 8),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 8 (by decide) (by decide)) 14074 1681⟩)))
(.branch 14077
(.leaf ⟨(.b 5 7),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 7 (by decide) (by decide)) 14075 1673⟩)
(.branch 14078
(.leaf ⟨(.b 5 6),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 6 (by decide) (by decide)) 14076 1666⟩)
(.leaf ⟨(.b 5 5),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 5 5 (by decide) (by decide)) 14077 1660⟩))))))
(.branch 14091
(.branch 14085
(.branch 14082
(.branch 14080
(.leaf ⟨(.b 6 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 38 (by decide) (by decide)) 1078 2387⟩)
(.branch 14081
(.leaf ⟨(.b 6 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 37 (by decide) (by decide)) 14079 2349⟩)
(.leaf ⟨(.b 6 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 36 (by decide) (by decide)) 14080 2312⟩)))
(.branch 14083
(.leaf ⟨(.b 6 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 35 (by decide) (by decide)) 14081 2276⟩)
(.branch 14084
(.leaf ⟨(.b 6 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 34 (by decide) (by decide)) 14082 2241⟩)
(.leaf ⟨(.b 6 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 33 (by decide) (by decide)) 14083 2207⟩))))
(.branch 14088
(.branch 14086
(.leaf ⟨(.b 6 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 32 (by decide) (by decide)) 14084 2174⟩)
(.branch 14087
(.leaf ⟨(.b 6 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 31 (by decide) (by decide)) 14085 2142⟩)
(.leaf ⟨(.b 6 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 30 (by decide) (by decide)) 14086 2111⟩)))
(.branch 14089
(.leaf ⟨(.b 6 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 29 (by decide) (by decide)) 14087 2081⟩)
(.branch 14090
(.leaf ⟨(.b 6 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 28 (by decide) (by decide)) 14088 2052⟩)
(.leaf ⟨(.b 6 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 27 (by decide) (by decide)) 14089 2024⟩)))))
(.branch 14097
(.branch 14094
(.branch 14092
(.leaf ⟨(.b 6 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 26 (by decide) (by decide)) 14090 1997⟩)
(.branch 14093
(.leaf ⟨(.b 6 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 6 25 (by decide) (by decide)) 14091 1971⟩)
(.leaf ⟨(.b 6 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 6 24 (by decide) (by decide)) 14092 1946⟩)))
(.branch 14095
(.leaf ⟨(.b 6 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 6 23 (by decide) (by decide)) 14093 1922⟩)
(.branch 14096
(.leaf ⟨(.b 6 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 6 22 (by decide) (by decide)) 14094 1899⟩)
(.leaf ⟨(.b 6 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 21 (by decide) (by decide)) 14095 1877⟩))))
(.branch 14100
(.branch 14098
(.leaf ⟨(.b 6 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 20 (by decide) (by decide)) 14096 1856⟩)
(.branch 14099
(.leaf ⟨(.b 6 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 19 (by decide) (by decide)) 14097 1836⟩)
(.leaf ⟨(.b 6 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 18 (by decide) (by decide)) 14098 1817⟩)))
(.branch 14101
(.leaf ⟨(.b 6 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 17 (by decide) (by decide)) 14099 1799⟩)
(.branch 14102
(.leaf ⟨(.b 6 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 16 (by decide) (by decide)) 14100 1782⟩)
(.leaf ⟨(.b 6 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 15 (by decide) (by decide)) 14101 1766⟩)))))))
(.branch 14127
(.branch 14115
(.branch 14109
(.branch 14106
(.branch 14104
(.leaf ⟨(.b 6 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 14 (by decide) (by decide)) 14102 1751⟩)
(.branch 14105
(.leaf ⟨(.b 6 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 13 (by decide) (by decide)) 14103 1737⟩)
(.leaf ⟨(.b 6 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 12 (by decide) (by decide)) 14104 1724⟩)))
(.branch 14107
(.leaf ⟨(.b 6 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 11 (by decide) (by decide)) 14105 1712⟩)
(.branch 14108
(.leaf ⟨(.b 6 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 10 (by decide) (by decide)) 14106 1701⟩)
(.leaf ⟨(.b 6 9),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 9 (by decide) (by decide)) 14107 1691⟩))))
(.branch 14112
(.branch 14110
(.leaf ⟨(.b 6 8),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 8 (by decide) (by decide)) 14108 1682⟩)
(.branch 14111
(.leaf ⟨(.b 6 7),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 7 (by decide) (by decide)) 14109 1674⟩)
(.leaf ⟨(.b 6 6),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 6 6 (by decide) (by decide)) 14110 1667⟩)))
(.branch 14113
(.leaf ⟨(.b 7 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 38 (by decide) (by decide)) 1111 2388⟩)
(.branch 14114
(.leaf ⟨(.b 7 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 37 (by decide) (by decide)) 14112 2350⟩)
(.leaf ⟨(.b 7 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 36 (by decide) (by decide)) 14113 2313⟩)))))
(.branch 14121
(.branch 14118
(.branch 14116
(.leaf ⟨(.b 7 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 35 (by decide) (by decide)) 14114 2277⟩)
(.branch 14117
(.leaf ⟨(.b 7 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 34 (by decide) (by decide)) 14115 2242⟩)
(.leaf ⟨(.b 7 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 33 (by decide) (by decide)) 14116 2208⟩)))
(.branch 14119
(.leaf ⟨(.b 7 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 32 (by decide) (by decide)) 14117 2175⟩)
(.branch 14120
(.leaf ⟨(.b 7 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 31 (by decide) (by decide)) 14118 2143⟩)
(.leaf ⟨(.b 7 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 30 (by decide) (by decide)) 14119 2112⟩))))
(.branch 14124
(.branch 14122
(.leaf ⟨(.b 7 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 29 (by decide) (by decide)) 14120 2082⟩)
(.branch 14123
(.leaf ⟨(.b 7 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 28 (by decide) (by decide)) 14121 2053⟩)
(.leaf ⟨(.b 7 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 27 (by decide) (by decide)) 14122 2025⟩)))
(.branch 14125
(.leaf ⟨(.b 7 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 26 (by decide) (by decide)) 14123 1998⟩)
(.branch 14126
(.leaf ⟨(.b 7 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 7 25 (by decide) (by decide)) 14124 1972⟩)
(.leaf ⟨(.b 7 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 7 24 (by decide) (by decide)) 14125 1947⟩))))))
(.branch 14139
(.branch 14133
(.branch 14130
(.branch 14128
(.leaf ⟨(.b 7 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 7 23 (by decide) (by decide)) 14126 1923⟩)
(.branch 14129
(.leaf ⟨(.b 7 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 7 22 (by decide) (by decide)) 14127 1900⟩)
(.leaf ⟨(.b 7 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 21 (by decide) (by decide)) 14128 1878⟩)))
(.branch 14131
(.leaf ⟨(.b 7 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 20 (by decide) (by decide)) 14129 1857⟩)
(.branch 14132
(.leaf ⟨(.b 7 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 19 (by decide) (by decide)) 14130 1837⟩)
(.leaf ⟨(.b 7 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 18 (by decide) (by decide)) 14131 1818⟩))))
(.branch 14136
(.branch 14134
(.leaf ⟨(.b 7 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 17 (by decide) (by decide)) 14132 1800⟩)
(.branch 14135
(.leaf ⟨(.b 7 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 16 (by decide) (by decide)) 14133 1783⟩)
(.leaf ⟨(.b 7 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 15 (by decide) (by decide)) 14134 1767⟩)))
(.branch 14137
(.leaf ⟨(.b 7 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 14 (by decide) (by decide)) 14135 1752⟩)
(.branch 14138
(.leaf ⟨(.b 7 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 13 (by decide) (by decide)) 14136 1738⟩)
(.leaf ⟨(.b 7 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 12 (by decide) (by decide)) 14137 1725⟩)))))
(.branch 14145
(.branch 14142
(.branch 14140
(.leaf ⟨(.b 7 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 11 (by decide) (by decide)) 14138 1713⟩)
(.branch 14141
(.leaf ⟨(.b 7 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 10 (by decide) (by decide)) 14139 1702⟩)
(.leaf ⟨(.b 7 9),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 9 (by decide) (by decide)) 14140 1692⟩)))
(.branch 14143
(.leaf ⟨(.b 7 8),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 8 (by decide) (by decide)) 14141 1683⟩)
(.branch 14144
(.leaf ⟨(.b 7 7),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 7 7 (by decide) (by decide)) 14142 1675⟩)
(.leaf ⟨(.b 8 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 38 (by decide) (by decide)) 1143 2389⟩))))
(.branch 14148
(.branch 14146
(.leaf ⟨(.b 8 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 37 (by decide) (by decide)) 14144 2351⟩)
(.branch 14147
(.leaf ⟨(.b 8 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 36 (by decide) (by decide)) 14145 2314⟩)
(.leaf ⟨(.b 8 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 35 (by decide) (by decide)) 14146 2278⟩)))
(.branch 14150
(.branch 14149
(.leaf ⟨(.b 8 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 34 (by decide) (by decide)) 14147 2243⟩)
(.leaf ⟨(.b 8 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 33 (by decide) (by decide)) 14148 2209⟩))
(.branch 14151
(.leaf ⟨(.b 8 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 32 (by decide) (by decide)) 14149 2176⟩)
(.leaf ⟨(.b 8 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 31 (by decide) (by decide)) 14150 2144⟩))))))))
(.branch 14201
(.branch 14176
(.branch 14164
(.branch 14158
(.branch 14155
(.branch 14153
(.leaf ⟨(.b 8 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 30 (by decide) (by decide)) 14151 2113⟩)
(.branch 14154
(.leaf ⟨(.b 8 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 29 (by decide) (by decide)) 14152 2083⟩)
(.leaf ⟨(.b 8 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 28 (by decide) (by decide)) 14153 2054⟩)))
(.branch 14156
(.leaf ⟨(.b 8 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 27 (by decide) (by decide)) 14154 2026⟩)
(.branch 14157
(.leaf ⟨(.b 8 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 26 (by decide) (by decide)) 14155 1999⟩)
(.leaf ⟨(.b 8 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 8 25 (by decide) (by decide)) 14156 1973⟩))))
(.branch 14161
(.branch 14159
(.leaf ⟨(.b 8 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 8 24 (by decide) (by decide)) 14157 1948⟩)
(.branch 14160
(.leaf ⟨(.b 8 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 8 23 (by decide) (by decide)) 14158 1924⟩)
(.leaf ⟨(.b 8 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 8 22 (by decide) (by decide)) 14159 1901⟩)))
(.branch 14162
(.leaf ⟨(.b 8 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 21 (by decide) (by decide)) 14160 1879⟩)
(.branch 14163
(.leaf ⟨(.b 8 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 20 (by decide) (by decide)) 14161 1858⟩)
(.leaf ⟨(.b 8 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 19 (by decide) (by decide)) 14162 1838⟩)))))
(.branch 14170
(.branch 14167
(.branch 14165
(.leaf ⟨(.b 8 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 18 (by decide) (by decide)) 14163 1819⟩)
(.branch 14166
(.leaf ⟨(.b 8 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 17 (by decide) (by decide)) 14164 1801⟩)
(.leaf ⟨(.b 8 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 16 (by decide) (by decide)) 14165 1784⟩)))
(.branch 14168
(.leaf ⟨(.b 8 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 15 (by decide) (by decide)) 14166 1768⟩)
(.branch 14169
(.leaf ⟨(.b 8 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 14 (by decide) (by decide)) 14167 1753⟩)
(.leaf ⟨(.b 8 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 13 (by decide) (by decide)) 14168 1739⟩))))
(.branch 14173
(.branch 14171
(.leaf ⟨(.b 8 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 12 (by decide) (by decide)) 14169 1726⟩)
(.branch 14172
(.leaf ⟨(.b 8 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 11 (by decide) (by decide)) 14170 1714⟩)
(.leaf ⟨(.b 8 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 10 (by decide) (by decide)) 14171 1703⟩)))
(.branch 14174
(.leaf ⟨(.b 8 9),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 9 (by decide) (by decide)) 14172 1693⟩)
(.branch 14175
(.leaf ⟨(.b 8 8),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 8 8 (by decide) (by decide)) 14173 1684⟩)
(.leaf ⟨(.b 9 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 38 (by decide) (by decide)) 1174 2390⟩))))))
(.branch 14188
(.branch 14182
(.branch 14179
(.branch 14177
(.leaf ⟨(.b 9 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 37 (by decide) (by decide)) 14175 2352⟩)
(.branch 14178
(.leaf ⟨(.b 9 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 36 (by decide) (by decide)) 14176 2315⟩)
(.leaf ⟨(.b 9 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 35 (by decide) (by decide)) 14177 2279⟩)))
(.branch 14180
(.leaf ⟨(.b 9 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 34 (by decide) (by decide)) 14178 2244⟩)
(.branch 14181
(.leaf ⟨(.b 9 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 33 (by decide) (by decide)) 14179 2210⟩)
(.leaf ⟨(.b 9 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 32 (by decide) (by decide)) 14180 2177⟩))))
(.branch 14185
(.branch 14183
(.leaf ⟨(.b 9 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 31 (by decide) (by decide)) 14181 2145⟩)
(.branch 14184
(.leaf ⟨(.b 9 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 30 (by decide) (by decide)) 14182 2114⟩)
(.leaf ⟨(.b 9 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 29 (by decide) (by decide)) 14183 2084⟩)))
(.branch 14186
(.leaf ⟨(.b 9 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 28 (by decide) (by decide)) 14184 2055⟩)
(.branch 14187
(.leaf ⟨(.b 9 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 27 (by decide) (by decide)) 14185 2027⟩)
(.leaf ⟨(.b 9 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 26 (by decide) (by decide)) 14186 2000⟩)))))
(.branch 14194
(.branch 14191
(.branch 14189
(.leaf ⟨(.b 9 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 9 25 (by decide) (by decide)) 14187 1974⟩)
(.branch 14190
(.leaf ⟨(.b 9 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 9 24 (by decide) (by decide)) 14188 1949⟩)
(.leaf ⟨(.b 9 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 9 23 (by decide) (by decide)) 14189 1925⟩)))
(.branch 14192
(.leaf ⟨(.b 9 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 9 22 (by decide) (by decide)) 14190 1902⟩)
(.branch 14193
(.leaf ⟨(.b 9 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 21 (by decide) (by decide)) 14191 1880⟩)
(.leaf ⟨(.b 9 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 20 (by decide) (by decide)) 14192 1859⟩))))
(.branch 14197
(.branch 14195
(.leaf ⟨(.b 9 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 19 (by decide) (by decide)) 14193 1839⟩)
(.branch 14196
(.leaf ⟨(.b 9 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 18 (by decide) (by decide)) 14194 1820⟩)
(.leaf ⟨(.b 9 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 17 (by decide) (by decide)) 14195 1802⟩)))
(.branch 14199
(.branch 14198
(.leaf ⟨(.b 9 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 16 (by decide) (by decide)) 14196 1785⟩)
(.leaf ⟨(.b 9 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 15 (by decide) (by decide)) 14197 1769⟩))
(.branch 14200
(.leaf ⟨(.b 9 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 14 (by decide) (by decide)) 14198 1754⟩)
(.leaf ⟨(.b 9 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 13 (by decide) (by decide)) 14199 1740⟩)))))))
(.branch 14225
(.branch 14213
(.branch 14207
(.branch 14204
(.branch 14202
(.leaf ⟨(.b 9 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 12 (by decide) (by decide)) 14200 1727⟩)
(.branch 14203
(.leaf ⟨(.b 9 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 11 (by decide) (by decide)) 14201 1715⟩)
(.leaf ⟨(.b 9 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 10 (by decide) (by decide)) 14202 1704⟩)))
(.branch 14205
(.leaf ⟨(.b 9 9),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 9 9 (by decide) (by decide)) 14203 1694⟩)
(.branch 14206
(.leaf ⟨(.b 10 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 38 (by decide) (by decide)) 1204 2391⟩)
(.leaf ⟨(.b 10 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 37 (by decide) (by decide)) 14205 2353⟩))))
(.branch 14210
(.branch 14208
(.leaf ⟨(.b 10 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 36 (by decide) (by decide)) 14206 2316⟩)
(.branch 14209
(.leaf ⟨(.b 10 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 35 (by decide) (by decide)) 14207 2280⟩)
(.leaf ⟨(.b 10 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 34 (by decide) (by decide)) 14208 2245⟩)))
(.branch 14211
(.leaf ⟨(.b 10 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 33 (by decide) (by decide)) 14209 2211⟩)
(.branch 14212
(.leaf ⟨(.b 10 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 32 (by decide) (by decide)) 14210 2178⟩)
(.leaf ⟨(.b 10 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 31 (by decide) (by decide)) 14211 2146⟩)))))
(.branch 14219
(.branch 14216
(.branch 14214
(.leaf ⟨(.b 10 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 30 (by decide) (by decide)) 14212 2115⟩)
(.branch 14215
(.leaf ⟨(.b 10 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 29 (by decide) (by decide)) 14213 2085⟩)
(.leaf ⟨(.b 10 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 28 (by decide) (by decide)) 14214 2056⟩)))
(.branch 14217
(.leaf ⟨(.b 10 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 27 (by decide) (by decide)) 14215 2028⟩)
(.branch 14218
(.leaf ⟨(.b 10 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 26 (by decide) (by decide)) 14216 2001⟩)
(.leaf ⟨(.b 10 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 10 25 (by decide) (by decide)) 14217 1975⟩))))
(.branch 14222
(.branch 14220
(.leaf ⟨(.b 10 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 10 24 (by decide) (by decide)) 14218 1950⟩)
(.branch 14221
(.leaf ⟨(.b 10 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 10 23 (by decide) (by decide)) 14219 1926⟩)
(.leaf ⟨(.b 10 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 10 22 (by decide) (by decide)) 14220 1903⟩)))
(.branch 14223
(.leaf ⟨(.b 10 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 21 (by decide) (by decide)) 14221 1881⟩)
(.branch 14224
(.leaf ⟨(.b 10 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 20 (by decide) (by decide)) 14222 1860⟩)
(.leaf ⟨(.b 10 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 19 (by decide) (by decide)) 14223 1840⟩))))))
(.branch 14237
(.branch 14231
(.branch 14228
(.branch 14226
(.leaf ⟨(.b 10 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 18 (by decide) (by decide)) 14224 1821⟩)
(.branch 14227
(.leaf ⟨(.b 10 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 17 (by decide) (by decide)) 14225 1803⟩)
(.leaf ⟨(.b 10 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 16 (by decide) (by decide)) 14226 1786⟩)))
(.branch 14229
(.leaf ⟨(.b 10 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 15 (by decide) (by decide)) 14227 1770⟩)
(.branch 14230
(.leaf ⟨(.b 10 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 14 (by decide) (by decide)) 14228 1755⟩)
(.leaf ⟨(.b 10 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 13 (by decide) (by decide)) 14229 1741⟩))))
(.branch 14234
(.branch 14232
(.leaf ⟨(.b 10 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 12 (by decide) (by decide)) 14230 1728⟩)
(.branch 14233
(.leaf ⟨(.b 10 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 11 (by decide) (by decide)) 14231 1716⟩)
(.leaf ⟨(.b 10 10),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 10 10 (by decide) (by decide)) 14232 1705⟩)))
(.branch 14235
(.leaf ⟨(.b 11 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 38 (by decide) (by decide)) 1233 2392⟩)
(.branch 14236
(.leaf ⟨(.b 11 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 37 (by decide) (by decide)) 14234 2354⟩)
(.leaf ⟨(.b 11 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 36 (by decide) (by decide)) 14235 2317⟩)))))
(.branch 14243
(.branch 14240
(.branch 14238
(.leaf ⟨(.b 11 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 35 (by decide) (by decide)) 14236 2281⟩)
(.branch 14239
(.leaf ⟨(.b 11 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 34 (by decide) (by decide)) 14237 2246⟩)
(.leaf ⟨(.b 11 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 33 (by decide) (by decide)) 14238 2212⟩)))
(.branch 14241
(.leaf ⟨(.b 11 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 32 (by decide) (by decide)) 14239 2179⟩)
(.branch 14242
(.leaf ⟨(.b 11 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 31 (by decide) (by decide)) 14240 2147⟩)
(.leaf ⟨(.b 11 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 30 (by decide) (by decide)) 14241 2116⟩))))
(.branch 14246
(.branch 14244
(.leaf ⟨(.b 11 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 29 (by decide) (by decide)) 14242 2086⟩)
(.branch 14245
(.leaf ⟨(.b 11 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 28 (by decide) (by decide)) 14243 2057⟩)
(.leaf ⟨(.b 11 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 27 (by decide) (by decide)) 14244 2029⟩)))
(.branch 14248
(.branch 14247
(.leaf ⟨(.b 11 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 26 (by decide) (by decide)) 14245 2002⟩)
(.leaf ⟨(.b 11 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 11 25 (by decide) (by decide)) 14246 1976⟩))
(.branch 14249
(.leaf ⟨(.b 11 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 11 24 (by decide) (by decide)) 14247 1951⟩)
(.leaf ⟨(.b 11 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 11 23 (by decide) (by decide)) 14248 1927⟩))))))))))
(.branch 14445
(.branch 14347
(.branch 14298
(.branch 14274
(.branch 14262
(.branch 14256
(.branch 14253
(.branch 14251
(.leaf ⟨(.b 11 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 11 22 (by decide) (by decide)) 14249 1904⟩)
(.branch 14252
(.leaf ⟨(.b 11 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 21 (by decide) (by decide)) 14250 1882⟩)
(.leaf ⟨(.b 11 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 20 (by decide) (by decide)) 14251 1861⟩)))
(.branch 14254
(.leaf ⟨(.b 11 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 19 (by decide) (by decide)) 14252 1841⟩)
(.branch 14255
(.leaf ⟨(.b 11 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 18 (by decide) (by decide)) 14253 1822⟩)
(.leaf ⟨(.b 11 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 17 (by decide) (by decide)) 14254 1804⟩))))
(.branch 14259
(.branch 14257
(.leaf ⟨(.b 11 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 16 (by decide) (by decide)) 14255 1787⟩)
(.branch 14258
(.leaf ⟨(.b 11 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 15 (by decide) (by decide)) 14256 1771⟩)
(.leaf ⟨(.b 11 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 14 (by decide) (by decide)) 14257 1756⟩)))
(.branch 14260
(.leaf ⟨(.b 11 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 13 (by decide) (by decide)) 14258 1742⟩)
(.branch 14261
(.leaf ⟨(.b 11 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 12 (by decide) (by decide)) 14259 1729⟩)
(.leaf ⟨(.b 11 11),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 11 11 (by decide) (by decide)) 14260 1717⟩)))))
(.branch 14268
(.branch 14265
(.branch 14263
(.leaf ⟨(.b 12 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 38 (by decide) (by decide)) 1261 2393⟩)
(.branch 14264
(.leaf ⟨(.b 12 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 37 (by decide) (by decide)) 14262 2355⟩)
(.leaf ⟨(.b 12 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 36 (by decide) (by decide)) 14263 2318⟩)))
(.branch 14266
(.leaf ⟨(.b 12 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 35 (by decide) (by decide)) 14264 2282⟩)
(.branch 14267
(.leaf ⟨(.b 12 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 34 (by decide) (by decide)) 14265 2247⟩)
(.leaf ⟨(.b 12 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 33 (by decide) (by decide)) 14266 2213⟩))))
(.branch 14271
(.branch 14269
(.leaf ⟨(.b 12 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 32 (by decide) (by decide)) 14267 2180⟩)
(.branch 14270
(.leaf ⟨(.b 12 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 31 (by decide) (by decide)) 14268 2148⟩)
(.leaf ⟨(.b 12 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 30 (by decide) (by decide)) 14269 2117⟩)))
(.branch 14272
(.leaf ⟨(.b 12 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 29 (by decide) (by decide)) 14270 2087⟩)
(.branch 14273
(.leaf ⟨(.b 12 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 28 (by decide) (by decide)) 14271 2058⟩)
(.leaf ⟨(.b 12 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 27 (by decide) (by decide)) 14272 2030⟩))))))
(.branch 14286
(.branch 14280
(.branch 14277
(.branch 14275
(.leaf ⟨(.b 12 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 26 (by decide) (by decide)) 14273 2003⟩)
(.branch 14276
(.leaf ⟨(.b 12 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 12 25 (by decide) (by decide)) 14274 1977⟩)
(.leaf ⟨(.b 12 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 12 24 (by decide) (by decide)) 14275 1952⟩)))
(.branch 14278
(.leaf ⟨(.b 12 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 12 23 (by decide) (by decide)) 14276 1928⟩)
(.branch 14279
(.leaf ⟨(.b 12 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 12 22 (by decide) (by decide)) 14277 1905⟩)
(.leaf ⟨(.b 12 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 21 (by decide) (by decide)) 14278 1883⟩))))
(.branch 14283
(.branch 14281
(.leaf ⟨(.b 12 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 20 (by decide) (by decide)) 14279 1862⟩)
(.branch 14282
(.leaf ⟨(.b 12 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 19 (by decide) (by decide)) 14280 1842⟩)
(.leaf ⟨(.b 12 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 18 (by decide) (by decide)) 14281 1823⟩)))
(.branch 14284
(.leaf ⟨(.b 12 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 17 (by decide) (by decide)) 14282 1805⟩)
(.branch 14285
(.leaf ⟨(.b 12 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 16 (by decide) (by decide)) 14283 1788⟩)
(.leaf ⟨(.b 12 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 15 (by decide) (by decide)) 14284 1772⟩)))))
(.branch 14292
(.branch 14289
(.branch 14287
(.leaf ⟨(.b 12 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 14 (by decide) (by decide)) 14285 1757⟩)
(.branch 14288
(.leaf ⟨(.b 12 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 13 (by decide) (by decide)) 14286 1743⟩)
(.leaf ⟨(.b 12 12),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 12 12 (by decide) (by decide)) 14287 1730⟩)))
(.branch 14290
(.leaf ⟨(.b 13 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 38 (by decide) (by decide)) 1288 2394⟩)
(.branch 14291
(.leaf ⟨(.b 13 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 37 (by decide) (by decide)) 14289 2356⟩)
(.leaf ⟨(.b 13 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 36 (by decide) (by decide)) 14290 2319⟩))))
(.branch 14295
(.branch 14293
(.leaf ⟨(.b 13 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 35 (by decide) (by decide)) 14291 2283⟩)
(.branch 14294
(.leaf ⟨(.b 13 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 34 (by decide) (by decide)) 14292 2248⟩)
(.leaf ⟨(.b 13 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 33 (by decide) (by decide)) 14293 2214⟩)))
(.branch 14296
(.leaf ⟨(.b 13 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 32 (by decide) (by decide)) 14294 2181⟩)
(.branch 14297
(.leaf ⟨(.b 13 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 31 (by decide) (by decide)) 14295 2149⟩)
(.leaf ⟨(.b 13 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 30 (by decide) (by decide)) 14296 2118⟩)))))))
(.branch 14322
(.branch 14310
(.branch 14304
(.branch 14301
(.branch 14299
(.leaf ⟨(.b 13 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 29 (by decide) (by decide)) 14297 2088⟩)
(.branch 14300
(.leaf ⟨(.b 13 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 28 (by decide) (by decide)) 14298 2059⟩)
(.leaf ⟨(.b 13 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 27 (by decide) (by decide)) 14299 2031⟩)))
(.branch 14302
(.leaf ⟨(.b 13 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 26 (by decide) (by decide)) 14300 2004⟩)
(.branch 14303
(.leaf ⟨(.b 13 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 13 25 (by decide) (by decide)) 14301 1978⟩)
(.leaf ⟨(.b 13 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 13 24 (by decide) (by decide)) 14302 1953⟩))))
(.branch 14307
(.branch 14305
(.leaf ⟨(.b 13 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 13 23 (by decide) (by decide)) 14303 1929⟩)
(.branch 14306
(.leaf ⟨(.b 13 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 13 22 (by decide) (by decide)) 14304 1906⟩)
(.leaf ⟨(.b 13 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 21 (by decide) (by decide)) 14305 1884⟩)))
(.branch 14308
(.leaf ⟨(.b 13 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 20 (by decide) (by decide)) 14306 1863⟩)
(.branch 14309
(.leaf ⟨(.b 13 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 19 (by decide) (by decide)) 14307 1843⟩)
(.leaf ⟨(.b 13 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 18 (by decide) (by decide)) 14308 1824⟩)))))
(.branch 14316
(.branch 14313
(.branch 14311
(.leaf ⟨(.b 13 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 17 (by decide) (by decide)) 14309 1806⟩)
(.branch 14312
(.leaf ⟨(.b 13 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 16 (by decide) (by decide)) 14310 1789⟩)
(.leaf ⟨(.b 13 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 15 (by decide) (by decide)) 14311 1773⟩)))
(.branch 14314
(.leaf ⟨(.b 13 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 14 (by decide) (by decide)) 14312 1758⟩)
(.branch 14315
(.leaf ⟨(.b 13 13),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 13 13 (by decide) (by decide)) 14313 1744⟩)
(.leaf ⟨(.b 14 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 38 (by decide) (by decide)) 1314 2395⟩))))
(.branch 14319
(.branch 14317
(.leaf ⟨(.b 14 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 37 (by decide) (by decide)) 14315 2357⟩)
(.branch 14318
(.leaf ⟨(.b 14 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 36 (by decide) (by decide)) 14316 2320⟩)
(.leaf ⟨(.b 14 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 35 (by decide) (by decide)) 14317 2284⟩)))
(.branch 14320
(.leaf ⟨(.b 14 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 34 (by decide) (by decide)) 14318 2249⟩)
(.branch 14321
(.leaf ⟨(.b 14 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 33 (by decide) (by decide)) 14319 2215⟩)
(.leaf ⟨(.b 14 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 32 (by decide) (by decide)) 14320 2182⟩))))))
(.branch 14334
(.branch 14328
(.branch 14325
(.branch 14323
(.leaf ⟨(.b 14 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 31 (by decide) (by decide)) 14321 2150⟩)
(.branch 14324
(.leaf ⟨(.b 14 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 30 (by decide) (by decide)) 14322 2119⟩)
(.leaf ⟨(.b 14 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 29 (by decide) (by decide)) 14323 2089⟩)))
(.branch 14326
(.leaf ⟨(.b 14 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 28 (by decide) (by decide)) 14324 2060⟩)
(.branch 14327
(.leaf ⟨(.b 14 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 27 (by decide) (by decide)) 14325 2032⟩)
(.leaf ⟨(.b 14 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 26 (by decide) (by decide)) 14326 2005⟩))))
(.branch 14331
(.branch 14329
(.leaf ⟨(.b 14 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 14 25 (by decide) (by decide)) 14327 1979⟩)
(.branch 14330
(.leaf ⟨(.b 14 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 14 24 (by decide) (by decide)) 14328 1954⟩)
(.leaf ⟨(.b 14 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 14 23 (by decide) (by decide)) 14329 1930⟩)))
(.branch 14332
(.leaf ⟨(.b 14 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 14 22 (by decide) (by decide)) 14330 1907⟩)
(.branch 14333
(.leaf ⟨(.b 14 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 21 (by decide) (by decide)) 14331 1885⟩)
(.leaf ⟨(.b 14 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 20 (by decide) (by decide)) 14332 1864⟩)))))
(.branch 14340
(.branch 14337
(.branch 14335
(.leaf ⟨(.b 14 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 19 (by decide) (by decide)) 14333 1844⟩)
(.branch 14336
(.leaf ⟨(.b 14 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 18 (by decide) (by decide)) 14334 1825⟩)
(.leaf ⟨(.b 14 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 17 (by decide) (by decide)) 14335 1807⟩)))
(.branch 14338
(.leaf ⟨(.b 14 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 16 (by decide) (by decide)) 14336 1790⟩)
(.branch 14339
(.leaf ⟨(.b 14 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 15 (by decide) (by decide)) 14337 1774⟩)
(.leaf ⟨(.b 14 14),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 14 14 (by decide) (by decide)) 14338 1759⟩))))
(.branch 14343
(.branch 14341
(.leaf ⟨(.b 15 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 38 (by decide) (by decide)) 1339 2396⟩)
(.branch 14342
(.leaf ⟨(.b 15 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 37 (by decide) (by decide)) 14340 2358⟩)
(.leaf ⟨(.b 15 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 36 (by decide) (by decide)) 14341 2321⟩)))
(.branch 14345
(.branch 14344
(.leaf ⟨(.b 15 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 35 (by decide) (by decide)) 14342 2285⟩)
(.leaf ⟨(.b 15 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 34 (by decide) (by decide)) 14343 2250⟩))
(.branch 14346
(.leaf ⟨(.b 15 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 33 (by decide) (by decide)) 14344 2216⟩)
(.leaf ⟨(.b 15 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 32 (by decide) (by decide)) 14345 2183⟩))))))))
(.branch 14396
(.branch 14371
(.branch 14359
(.branch 14353
(.branch 14350
(.branch 14348
(.leaf ⟨(.b 15 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 31 (by decide) (by decide)) 14346 2151⟩)
(.branch 14349
(.leaf ⟨(.b 15 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 30 (by decide) (by decide)) 14347 2120⟩)
(.leaf ⟨(.b 15 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 29 (by decide) (by decide)) 14348 2090⟩)))
(.branch 14351
(.leaf ⟨(.b 15 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 28 (by decide) (by decide)) 14349 2061⟩)
(.branch 14352
(.leaf ⟨(.b 15 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 27 (by decide) (by decide)) 14350 2033⟩)
(.leaf ⟨(.b 15 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 26 (by decide) (by decide)) 14351 2006⟩))))
(.branch 14356
(.branch 14354
(.leaf ⟨(.b 15 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 15 25 (by decide) (by decide)) 14352 1980⟩)
(.branch 14355
(.leaf ⟨(.b 15 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 15 24 (by decide) (by decide)) 14353 1955⟩)
(.leaf ⟨(.b 15 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 15 23 (by decide) (by decide)) 14354 1931⟩)))
(.branch 14357
(.leaf ⟨(.b 15 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 15 22 (by decide) (by decide)) 14355 1908⟩)
(.branch 14358
(.leaf ⟨(.b 15 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 21 (by decide) (by decide)) 14356 1886⟩)
(.leaf ⟨(.b 15 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 20 (by decide) (by decide)) 14357 1865⟩)))))
(.branch 14365
(.branch 14362
(.branch 14360
(.leaf ⟨(.b 15 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 19 (by decide) (by decide)) 14358 1845⟩)
(.branch 14361
(.leaf ⟨(.b 15 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 18 (by decide) (by decide)) 14359 1826⟩)
(.leaf ⟨(.b 15 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 17 (by decide) (by decide)) 14360 1808⟩)))
(.branch 14363
(.leaf ⟨(.b 15 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 16 (by decide) (by decide)) 14361 1791⟩)
(.branch 14364
(.leaf ⟨(.b 15 15),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 15 15 (by decide) (by decide)) 14362 1775⟩)
(.leaf ⟨(.b 16 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 38 (by decide) (by decide)) 1363 2397⟩))))
(.branch 14368
(.branch 14366
(.leaf ⟨(.b 16 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 37 (by decide) (by decide)) 14364 2359⟩)
(.branch 14367
(.leaf ⟨(.b 16 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 36 (by decide) (by decide)) 14365 2322⟩)
(.leaf ⟨(.b 16 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 35 (by decide) (by decide)) 14366 2286⟩)))
(.branch 14369
(.leaf ⟨(.b 16 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 34 (by decide) (by decide)) 14367 2251⟩)
(.branch 14370
(.leaf ⟨(.b 16 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 33 (by decide) (by decide)) 14368 2217⟩)
(.leaf ⟨(.b 16 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 32 (by decide) (by decide)) 14369 2184⟩))))))
(.branch 14383
(.branch 14377
(.branch 14374
(.branch 14372
(.leaf ⟨(.b 16 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 31 (by decide) (by decide)) 14370 2152⟩)
(.branch 14373
(.leaf ⟨(.b 16 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 30 (by decide) (by decide)) 14371 2121⟩)
(.leaf ⟨(.b 16 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 29 (by decide) (by decide)) 14372 2091⟩)))
(.branch 14375
(.leaf ⟨(.b 16 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 28 (by decide) (by decide)) 14373 2062⟩)
(.branch 14376
(.leaf ⟨(.b 16 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 27 (by decide) (by decide)) 14374 2034⟩)
(.leaf ⟨(.b 16 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 26 (by decide) (by decide)) 14375 2007⟩))))
(.branch 14380
(.branch 14378
(.leaf ⟨(.b 16 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 16 25 (by decide) (by decide)) 14376 1981⟩)
(.branch 14379
(.leaf ⟨(.b 16 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 16 24 (by decide) (by decide)) 14377 1956⟩)
(.leaf ⟨(.b 16 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 16 23 (by decide) (by decide)) 14378 1932⟩)))
(.branch 14381
(.leaf ⟨(.b 16 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 16 22 (by decide) (by decide)) 14379 1909⟩)
(.branch 14382
(.leaf ⟨(.b 16 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 21 (by decide) (by decide)) 14380 1887⟩)
(.leaf ⟨(.b 16 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 20 (by decide) (by decide)) 14381 1866⟩)))))
(.branch 14389
(.branch 14386
(.branch 14384
(.leaf ⟨(.b 16 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 19 (by decide) (by decide)) 14382 1846⟩)
(.branch 14385
(.leaf ⟨(.b 16 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 18 (by decide) (by decide)) 14383 1827⟩)
(.leaf ⟨(.b 16 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 17 (by decide) (by decide)) 14384 1809⟩)))
(.branch 14387
(.leaf ⟨(.b 16 16),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 16 16 (by decide) (by decide)) 14385 1792⟩)
(.branch 14388
(.leaf ⟨(.b 17 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 38 (by decide) (by decide)) 1386 2398⟩)
(.leaf ⟨(.b 17 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 37 (by decide) (by decide)) 14387 2360⟩))))
(.branch 14392
(.branch 14390
(.leaf ⟨(.b 17 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 36 (by decide) (by decide)) 14388 2323⟩)
(.branch 14391
(.leaf ⟨(.b 17 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 35 (by decide) (by decide)) 14389 2287⟩)
(.leaf ⟨(.b 17 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 34 (by decide) (by decide)) 14390 2252⟩)))
(.branch 14394
(.branch 14393
(.leaf ⟨(.b 17 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 33 (by decide) (by decide)) 14391 2218⟩)
(.leaf ⟨(.b 17 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 32 (by decide) (by decide)) 14392 2185⟩))
(.branch 14395
(.leaf ⟨(.b 17 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 31 (by decide) (by decide)) 14393 2153⟩)
(.leaf ⟨(.b 17 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 30 (by decide) (by decide)) 14394 2122⟩)))))))
(.branch 14420
(.branch 14408
(.branch 14402
(.branch 14399
(.branch 14397
(.leaf ⟨(.b 17 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 29 (by decide) (by decide)) 14395 2092⟩)
(.branch 14398
(.leaf ⟨(.b 17 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 28 (by decide) (by decide)) 14396 2063⟩)
(.leaf ⟨(.b 17 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 27 (by decide) (by decide)) 14397 2035⟩)))
(.branch 14400
(.leaf ⟨(.b 17 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 26 (by decide) (by decide)) 14398 2008⟩)
(.branch 14401
(.leaf ⟨(.b 17 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 17 25 (by decide) (by decide)) 14399 1982⟩)
(.leaf ⟨(.b 17 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 17 24 (by decide) (by decide)) 14400 1957⟩))))
(.branch 14405
(.branch 14403
(.leaf ⟨(.b 17 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 17 23 (by decide) (by decide)) 14401 1933⟩)
(.branch 14404
(.leaf ⟨(.b 17 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 17 22 (by decide) (by decide)) 14402 1910⟩)
(.leaf ⟨(.b 17 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 17 21 (by decide) (by decide)) 14403 1888⟩)))
(.branch 14406
(.leaf ⟨(.b 17 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 17 20 (by decide) (by decide)) 14404 1867⟩)
(.branch 14407
(.leaf ⟨(.b 17 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 17 19 (by decide) (by decide)) 14405 1847⟩)
(.leaf ⟨(.b 17 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 17 18 (by decide) (by decide)) 14406 1828⟩)))))
(.branch 14414
(.branch 14411
(.branch 14409
(.leaf ⟨(.b 17 17),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 17 17 (by decide) (by decide)) 14407 1810⟩)
(.branch 14410
(.leaf ⟨(.b 18 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 38 (by decide) (by decide)) 1408 2399⟩)
(.leaf ⟨(.b 18 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 37 (by decide) (by decide)) 14409 2361⟩)))
(.branch 14412
(.leaf ⟨(.b 18 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 36 (by decide) (by decide)) 14410 2324⟩)
(.branch 14413
(.leaf ⟨(.b 18 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 35 (by decide) (by decide)) 14411 2288⟩)
(.leaf ⟨(.b 18 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 34 (by decide) (by decide)) 14412 2253⟩))))
(.branch 14417
(.branch 14415
(.leaf ⟨(.b 18 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 33 (by decide) (by decide)) 14413 2219⟩)
(.branch 14416
(.leaf ⟨(.b 18 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 32 (by decide) (by decide)) 14414 2186⟩)
(.leaf ⟨(.b 18 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 31 (by decide) (by decide)) 14415 2154⟩)))
(.branch 14418
(.leaf ⟨(.b 18 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 30 (by decide) (by decide)) 14416 2123⟩)
(.branch 14419
(.leaf ⟨(.b 18 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 29 (by decide) (by decide)) 14417 2093⟩)
(.leaf ⟨(.b 18 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 28 (by decide) (by decide)) 14418 2064⟩))))))
(.branch 14432
(.branch 14426
(.branch 14423
(.branch 14421
(.leaf ⟨(.b 18 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 27 (by decide) (by decide)) 14419 2036⟩)
(.branch 14422
(.leaf ⟨(.b 18 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 26 (by decide) (by decide)) 14420 2009⟩)
(.leaf ⟨(.b 18 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 18 25 (by decide) (by decide)) 14421 1983⟩)))
(.branch 14424
(.leaf ⟨(.b 18 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 18 24 (by decide) (by decide)) 14422 1958⟩)
(.branch 14425
(.leaf ⟨(.b 18 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 18 23 (by decide) (by decide)) 14423 1934⟩)
(.leaf ⟨(.b 18 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 18 22 (by decide) (by decide)) 14424 1911⟩))))
(.branch 14429
(.branch 14427
(.leaf ⟨(.b 18 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 18 21 (by decide) (by decide)) 14425 1889⟩)
(.branch 14428
(.leaf ⟨(.b 18 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 18 20 (by decide) (by decide)) 14426 1868⟩)
(.leaf ⟨(.b 18 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 18 19 (by decide) (by decide)) 14427 1848⟩)))
(.branch 14430
(.leaf ⟨(.b 18 18),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 18 18 (by decide) (by decide)) 14428 1829⟩)
(.branch 14431
(.leaf ⟨(.b 19 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 38 (by decide) (by decide)) 1429 2400⟩)
(.leaf ⟨(.b 19 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 37 (by decide) (by decide)) 14430 2362⟩)))))
(.branch 14438
(.branch 14435
(.branch 14433
(.leaf ⟨(.b 19 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 36 (by decide) (by decide)) 14431 2325⟩)
(.branch 14434
(.leaf ⟨(.b 19 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 35 (by decide) (by decide)) 14432 2289⟩)
(.leaf ⟨(.b 19 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 34 (by decide) (by decide)) 14433 2254⟩)))
(.branch 14436
(.leaf ⟨(.b 19 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 33 (by decide) (by decide)) 14434 2220⟩)
(.branch 14437
(.leaf ⟨(.b 19 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 32 (by decide) (by decide)) 14435 2187⟩)
(.leaf ⟨(.b 19 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 31 (by decide) (by decide)) 14436 2155⟩))))
(.branch 14441
(.branch 14439
(.leaf ⟨(.b 19 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 30 (by decide) (by decide)) 14437 2124⟩)
(.branch 14440
(.leaf ⟨(.b 19 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 29 (by decide) (by decide)) 14438 2094⟩)
(.leaf ⟨(.b 19 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 28 (by decide) (by decide)) 14439 2065⟩)))
(.branch 14443
(.branch 14442
(.leaf ⟨(.b 19 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 27 (by decide) (by decide)) 14440 2037⟩)
(.leaf ⟨(.b 19 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 26 (by decide) (by decide)) 14441 2010⟩))
(.branch 14444
(.leaf ⟨(.b 19 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 19 25 (by decide) (by decide)) 14442 1984⟩)
(.leaf ⟨(.b 19 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 19 24 (by decide) (by decide)) 14443 1959⟩)))))))))
(.branch 14542
(.branch 14493
(.branch 14469
(.branch 14457
(.branch 14451
(.branch 14448
(.branch 14446
(.leaf ⟨(.b 19 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 19 23 (by decide) (by decide)) 14444 1935⟩)
(.branch 14447
(.leaf ⟨(.b 19 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 19 22 (by decide) (by decide)) 14445 1912⟩)
(.leaf ⟨(.b 19 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 19 21 (by decide) (by decide)) 14446 1890⟩)))
(.branch 14449
(.leaf ⟨(.b 19 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 19 20 (by decide) (by decide)) 14447 1869⟩)
(.branch 14450
(.leaf ⟨(.b 19 19),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 19 19 (by decide) (by decide)) 14448 1849⟩)
(.leaf ⟨(.b 20 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 38 (by decide) (by decide)) 1449 2401⟩))))
(.branch 14454
(.branch 14452
(.leaf ⟨(.b 20 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 37 (by decide) (by decide)) 14450 2363⟩)
(.branch 14453
(.leaf ⟨(.b 20 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 36 (by decide) (by decide)) 14451 2326⟩)
(.leaf ⟨(.b 20 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 35 (by decide) (by decide)) 14452 2290⟩)))
(.branch 14455
(.leaf ⟨(.b 20 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 34 (by decide) (by decide)) 14453 2255⟩)
(.branch 14456
(.leaf ⟨(.b 20 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 33 (by decide) (by decide)) 14454 2221⟩)
(.leaf ⟨(.b 20 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 32 (by decide) (by decide)) 14455 2188⟩)))))
(.branch 14463
(.branch 14460
(.branch 14458
(.leaf ⟨(.b 20 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 31 (by decide) (by decide)) 14456 2156⟩)
(.branch 14459
(.leaf ⟨(.b 20 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 30 (by decide) (by decide)) 14457 2125⟩)
(.leaf ⟨(.b 20 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 29 (by decide) (by decide)) 14458 2095⟩)))
(.branch 14461
(.leaf ⟨(.b 20 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 28 (by decide) (by decide)) 14459 2066⟩)
(.branch 14462
(.leaf ⟨(.b 20 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 27 (by decide) (by decide)) 14460 2038⟩)
(.leaf ⟨(.b 20 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 26 (by decide) (by decide)) 14461 2011⟩))))
(.branch 14466
(.branch 14464
(.leaf ⟨(.b 20 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 20 25 (by decide) (by decide)) 14462 1985⟩)
(.branch 14465
(.leaf ⟨(.b 20 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 20 24 (by decide) (by decide)) 14463 1960⟩)
(.leaf ⟨(.b 20 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 20 23 (by decide) (by decide)) 14464 1936⟩)))
(.branch 14467
(.leaf ⟨(.b 20 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 20 22 (by decide) (by decide)) 14465 1913⟩)
(.branch 14468
(.leaf ⟨(.b 20 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 20 21 (by decide) (by decide)) 14466 1891⟩)
(.leaf ⟨(.b 20 20),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 20 20 (by decide) (by decide)) 14467 1870⟩))))))
(.branch 14481
(.branch 14475
(.branch 14472
(.branch 14470
(.leaf ⟨(.b 21 38),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 38 (by decide) (by decide)) 1468 2402⟩)
(.branch 14471
(.leaf ⟨(.b 21 37),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 37 (by decide) (by decide)) 14469 2364⟩)
(.leaf ⟨(.b 21 36),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 36 (by decide) (by decide)) 14470 2327⟩)))
(.branch 14473
(.leaf ⟨(.b 21 35),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 35 (by decide) (by decide)) 14471 2291⟩)
(.branch 14474
(.leaf ⟨(.b 21 34),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 34 (by decide) (by decide)) 14472 2256⟩)
(.leaf ⟨(.b 21 33),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 33 (by decide) (by decide)) 14473 2222⟩))))
(.branch 14478
(.branch 14476
(.leaf ⟨(.b 21 32),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 32 (by decide) (by decide)) 14474 2189⟩)
(.branch 14477
(.leaf ⟨(.b 21 31),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 31 (by decide) (by decide)) 14475 2157⟩)
(.leaf ⟨(.b 21 30),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 30 (by decide) (by decide)) 14476 2126⟩)))
(.branch 14479
(.leaf ⟨(.b 21 29),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 29 (by decide) (by decide)) 14477 2096⟩)
(.branch 14480
(.leaf ⟨(.b 21 28),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 28 (by decide) (by decide)) 14478 2067⟩)
(.leaf ⟨(.b 21 27),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 27 (by decide) (by decide)) 14479 2039⟩)))))
(.branch 14487
(.branch 14484
(.branch 14482
(.leaf ⟨(.b 21 26),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 26 (by decide) (by decide)) 14480 2012⟩)
(.branch 14483
(.leaf ⟨(.b 21 25),140228550070990274269000000000000000000000000000000000000000000000000,.step (.bPartition 21 25 (by decide) (by decide)) 14481 1986⟩)
(.leaf ⟨(.b 21 24),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 21 24 (by decide) (by decide)) 14482 1961⟩)))
(.branch 14485
(.leaf ⟨(.b 21 23),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 21 23 (by decide) (by decide)) 14483 1937⟩)
(.branch 14486
(.leaf ⟨(.b 21 22),13533370983424283183000000000000000000000000000000000000000000000000000,.step (.bPartition 21 22 (by decide) (by decide)) 14484 1914⟩)
(.leaf ⟨(.b 21 21),14950651924184496263000000000000000000000000000000000000000000000000000,.step (.bPartition 21 21 (by decide) (by decide)) 14485 1892⟩))))
(.branch 14490
(.branch 14488
(.leaf ⟨(.b 22 38),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 38 (by decide) (by decide)) 1486 2403⟩)
(.branch 14489
(.leaf ⟨(.b 22 37),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 37 (by decide) (by decide)) 14487 2365⟩)
(.leaf ⟨(.b 22 36),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 36 (by decide) (by decide)) 14488 2328⟩)))
(.branch 14491
(.leaf ⟨(.b 22 35),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 35 (by decide) (by decide)) 14489 2292⟩)
(.branch 14492
(.leaf ⟨(.b 22 34),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 34 (by decide) (by decide)) 14490 2257⟩)
(.leaf ⟨(.b 22 33),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 22 33 (by decide) (by decide)) 14491 2223⟩)))))))
(.branch 14517
(.branch 14505
(.branch 14499
(.branch 14496
(.branch 14494
(.leaf ⟨(.b 22 32),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 32 (by decide) (by decide)) 14492 2190⟩)
(.branch 14495
(.leaf ⟨(.b 22 31),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 31 (by decide) (by decide)) 14493 2158⟩)
(.leaf ⟨(.b 22 30),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 30 (by decide) (by decide)) 14494 2127⟩)))
(.branch 14497
(.leaf ⟨(.b 22 29),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 29 (by decide) (by decide)) 14495 2097⟩)
(.branch 14498
(.leaf ⟨(.b 22 28),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 28 (by decide) (by decide)) 14496 2068⟩)
(.leaf ⟨(.b 22 27),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 22 27 (by decide) (by decide)) 14497 2040⟩))))
(.branch 14502
(.branch 14500
(.leaf ⟨(.b 22 26),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 22 26 (by decide) (by decide)) 14498 2013⟩)
(.branch 14501
(.leaf ⟨(.b 22 25),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 22 25 (by decide) (by decide)) 14499 1987⟩)
(.leaf ⟨(.b 22 24),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 22 24 (by decide) (by decide)) 14500 1962⟩)))
(.branch 14503
(.leaf ⟨(.b 22 23),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 22 23 (by decide) (by decide)) 14501 1938⟩)
(.branch 14504
(.leaf ⟨(.b 22 22),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 22 22 (by decide) (by decide)) 14502 1915⟩)
(.leaf ⟨(.b 23 38),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 38 (by decide) (by decide)) 1503 2404⟩)))))
(.branch 14511
(.branch 14508
(.branch 14506
(.leaf ⟨(.b 23 37),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 37 (by decide) (by decide)) 14504 2366⟩)
(.branch 14507
(.leaf ⟨(.b 23 36),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 36 (by decide) (by decide)) 14505 2329⟩)
(.leaf ⟨(.b 23 35),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 35 (by decide) (by decide)) 14506 2293⟩)))
(.branch 14509
(.leaf ⟨(.b 23 34),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 34 (by decide) (by decide)) 14507 2258⟩)
(.branch 14510
(.leaf ⟨(.b 23 33),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 23 33 (by decide) (by decide)) 14508 2224⟩)
(.leaf ⟨(.b 23 32),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 32 (by decide) (by decide)) 14509 2191⟩))))
(.branch 14514
(.branch 14512
(.leaf ⟨(.b 23 31),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 31 (by decide) (by decide)) 14510 2159⟩)
(.branch 14513
(.leaf ⟨(.b 23 30),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 30 (by decide) (by decide)) 14511 2128⟩)
(.leaf ⟨(.b 23 29),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 29 (by decide) (by decide)) 14512 2098⟩)))
(.branch 14515
(.leaf ⟨(.b 23 28),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 28 (by decide) (by decide)) 14513 2069⟩)
(.branch 14516
(.leaf ⟨(.b 23 27),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 23 27 (by decide) (by decide)) 14514 2041⟩)
(.leaf ⟨(.b 23 26),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 23 26 (by decide) (by decide)) 14515 2014⟩))))))
(.branch 14529
(.branch 14523
(.branch 14520
(.branch 14518
(.leaf ⟨(.b 23 25),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 23 25 (by decide) (by decide)) 14516 1988⟩)
(.branch 14519
(.leaf ⟨(.b 23 24),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 23 24 (by decide) (by decide)) 14517 1963⟩)
(.leaf ⟨(.b 23 23),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 23 23 (by decide) (by decide)) 14518 1939⟩)))
(.branch 14521
(.leaf ⟨(.b 24 38),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 38 (by decide) (by decide)) 1519 2405⟩)
(.branch 14522
(.leaf ⟨(.b 24 37),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 37 (by decide) (by decide)) 14520 2367⟩)
(.leaf ⟨(.b 24 36),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 36 (by decide) (by decide)) 14521 2330⟩))))
(.branch 14526
(.branch 14524
(.leaf ⟨(.b 24 35),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 35 (by decide) (by decide)) 14522 2294⟩)
(.branch 14525
(.leaf ⟨(.b 24 34),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 34 (by decide) (by decide)) 14523 2259⟩)
(.leaf ⟨(.b 24 33),175224909909950574269000000000000000000000000000000000000000000000000,.step (.bPartition 24 33 (by decide) (by decide)) 14524 2225⟩)))
(.branch 14527
(.leaf ⟨(.b 24 32),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 32 (by decide) (by decide)) 14525 2192⟩)
(.branch 14528
(.leaf ⟨(.b 24 31),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 31 (by decide) (by decide)) 14526 2160⟩)
(.leaf ⟨(.b 24 30),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 30 (by decide) (by decide)) 14527 2129⟩)))))
(.branch 14535
(.branch 14532
(.branch 14530
(.leaf ⟨(.b 24 29),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 29 (by decide) (by decide)) 14528 2099⟩)
(.branch 14531
(.leaf ⟨(.b 24 28),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 28 (by decide) (by decide)) 14529 2070⟩)
(.leaf ⟨(.b 24 27),372543804772639454269000000000000000000000000000000000000000000000000,.step (.bPartition 24 27 (by decide) (by decide)) 14530 2042⟩)))
(.branch 14533
(.leaf ⟨(.b 24 26),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 24 26 (by decide) (by decide)) 14531 2015⟩)
(.branch 14534
(.leaf ⟨(.b 24 25),3547376415524672954269000000000000000000000000000000000000000000000000,.step (.bPartition 24 25 (by decide) (by decide)) 14532 1989⟩)
(.leaf ⟨(.b 24 24),16940518848877965863000000000000000000000000000000000000000000000000000,.step (.bPartition 24 24 (by decide) (by decide)) 14533 1964⟩))))
(.branch 14538
(.branch 14536
(.leaf ⟨(.b 25 38),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 38 (by decide) (by decide)) 1534 2406⟩)
(.branch 14537
(.leaf ⟨(.b 25 37),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 37 (by decide) (by decide)) 14535 2368⟩)
(.leaf ⟨(.b 25 36),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 36 (by decide) (by decide)) 14536 2331⟩)))
(.branch 14540
(.branch 14539
(.leaf ⟨(.b 25 35),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 35 (by decide) (by decide)) 14537 2295⟩)
(.leaf ⟨(.b 25 34),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 34 (by decide) (by decide)) 14538 2260⟩))
(.branch 14541
(.leaf ⟨(.b 25 33),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 25 33 (by decide) (by decide)) 14539 2226⟩)
(.leaf ⟨(.b 25 32),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 32 (by decide) (by decide)) 14540 2193⟩))))))))
(.branch 14591
(.branch 14566
(.branch 14554
(.branch 14548
(.branch 14545
(.branch 14543
(.leaf ⟨(.b 25 31),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 31 (by decide) (by decide)) 14541 2161⟩)
(.branch 14544
(.leaf ⟨(.b 25 30),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 30 (by decide) (by decide)) 14542 2130⟩)
(.leaf ⟨(.b 25 29),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 29 (by decide) (by decide)) 14543 2100⟩)))
(.branch 14546
(.leaf ⟨(.b 25 28),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 28 (by decide) (by decide)) 14544 2071⟩)
(.branch 14547
(.leaf ⟨(.b 25 27),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 25 27 (by decide) (by decide)) 14545 2043⟩)
(.leaf ⟨(.b 25 26),57456285945112239781000000000000000000000000000000000000000000000000000,.step (.bPartition 25 26 (by decide) (by decide)) 14546 2016⟩))))
(.branch 14551
(.branch 14549
(.leaf ⟨(.b 25 25),57456285945112239781000000000000000000000000000000000000000000000000000,.step (.bPartition 25 25 (by decide) (by decide)) 14547 1990⟩)
(.branch 14550
(.leaf ⟨(.b 26 38),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 38 (by decide) (by decide)) 1548 2407⟩)
(.leaf ⟨(.b 26 37),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 37 (by decide) (by decide)) 14549 2369⟩)))
(.branch 14552
(.leaf ⟨(.b 26 36),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 36 (by decide) (by decide)) 14550 2332⟩)
(.branch 14553
(.leaf ⟨(.b 26 35),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 35 (by decide) (by decide)) 14551 2296⟩)
(.leaf ⟨(.b 26 34),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 34 (by decide) (by decide)) 14552 2261⟩)))))
(.branch 14560
(.branch 14557
(.branch 14555
(.leaf ⟨(.b 26 33),4090895000090800577100000000000000000000000000000000000000000000000000,.step (.bPartition 26 33 (by decide) (by decide)) 14553 2227⟩)
(.branch 14556
(.leaf ⟨(.b 26 32),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 32 (by decide) (by decide)) 14554 2194⟩)
(.leaf ⟨(.b 26 31),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 31 (by decide) (by decide)) 14555 2162⟩)))
(.branch 14558
(.leaf ⟨(.b 26 30),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 30 (by decide) (by decide)) 14556 2131⟩)
(.branch 14559
(.leaf ⟨(.b 26 29),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 29 (by decide) (by decide)) 14557 2101⟩)
(.leaf ⟨(.b 26 28),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 28 (by decide) (by decide)) 14558 2072⟩))))
(.branch 14563
(.branch 14561
(.leaf ⟨(.b 26 27),4288213894953489457100000000000000000000000000000000000000000000000000,.step (.bPartition 26 27 (by decide) (by decide)) 14559 2044⟩)
(.branch 14562
(.leaf ⟨(.b 26 26),57456285945112239781000000000000000000000000000000000000000000000000000,.step (.bPartition 26 26 (by decide) (by decide)) 14560 2017⟩)
(.leaf ⟨(.b 27 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 38 (by decide) (by decide)) 1561 2408⟩)))
(.branch 14564
(.leaf ⟨(.b 27 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 37 (by decide) (by decide)) 14562 2370⟩)
(.branch 14565
(.leaf ⟨(.b 27 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 36 (by decide) (by decide)) 14563 2333⟩)
(.leaf ⟨(.b 27 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 35 (by decide) (by decide)) 14564 2297⟩))))))
(.branch 14578
(.branch 14572
(.branch 14569
(.branch 14567
(.leaf ⟨(.b 27 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 34 (by decide) (by decide)) 14565 2262⟩)
(.branch 14568
(.leaf ⟨(.b 27 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 27 33 (by decide) (by decide)) 14566 2228⟩)
(.leaf ⟨(.b 27 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 32 (by decide) (by decide)) 14567 2195⟩)))
(.branch 14570
(.leaf ⟨(.b 27 31),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 31 (by decide) (by decide)) 14568 2163⟩)
(.branch 14571
(.leaf ⟨(.b 27 30),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 30 (by decide) (by decide)) 14569 2132⟩)
(.leaf ⟨(.b 27 29),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 29 (by decide) (by decide)) 14570 2102⟩))))
(.branch 14575
(.branch 14573
(.leaf ⟨(.b 27 28),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 28 (by decide) (by decide)) 14571 2073⟩)
(.branch 14574
(.leaf ⟨(.b 27 27),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 27 27 (by decide) (by decide)) 14572 2045⟩)
(.leaf ⟨(.b 28 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 38 (by decide) (by decide)) 1573 2409⟩)))
(.branch 14576
(.leaf ⟨(.b 28 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 37 (by decide) (by decide)) 14574 2371⟩)
(.branch 14577
(.leaf ⟨(.b 28 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 36 (by decide) (by decide)) 14575 2334⟩)
(.leaf ⟨(.b 28 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 35 (by decide) (by decide)) 14576 2298⟩)))))
(.branch 14584
(.branch 14581
(.branch 14579
(.leaf ⟨(.b 28 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 34 (by decide) (by decide)) 14577 2263⟩)
(.branch 14580
(.leaf ⟨(.b 28 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 28 33 (by decide) (by decide)) 14578 2229⟩)
(.leaf ⟨(.b 28 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 28 32 (by decide) (by decide)) 14579 2196⟩)))
(.branch 14582
(.leaf ⟨(.b 28 31),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 28 31 (by decide) (by decide)) 14580 2164⟩)
(.branch 14583
(.leaf ⟨(.b 28 30),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 28 30 (by decide) (by decide)) 14581 2133⟩)
(.leaf ⟨(.b 28 29),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 28 29 (by decide) (by decide)) 14582 2103⟩))))
(.branch 14587
(.branch 14585
(.leaf ⟨(.b 28 28),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 28 28 (by decide) (by decide)) 14583 2074⟩)
(.branch 14586
(.leaf ⟨(.b 29 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 38 (by decide) (by decide)) 1584 2410⟩)
(.leaf ⟨(.b 29 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 37 (by decide) (by decide)) 14585 2372⟩)))
(.branch 14589
(.branch 14588
(.leaf ⟨(.b 29 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 36 (by decide) (by decide)) 14586 2335⟩)
(.leaf ⟨(.b 29 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 35 (by decide) (by decide)) 14587 2299⟩))
(.branch 14590
(.leaf ⟨(.b 29 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 34 (by decide) (by decide)) 14588 2264⟩)
(.leaf ⟨(.b 29 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 29 33 (by decide) (by decide)) 14589 2230⟩)))))))
(.branch 14615
(.branch 14603
(.branch 14597
(.branch 14594
(.branch 14592
(.leaf ⟨(.b 29 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 29 32 (by decide) (by decide)) 14590 2197⟩)
(.branch 14593
(.leaf ⟨(.b 29 31),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 29 31 (by decide) (by decide)) 14591 2165⟩)
(.leaf ⟨(.b 29 30),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 29 30 (by decide) (by decide)) 14592 2134⟩)))
(.branch 14595
(.leaf ⟨(.b 29 29),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 29 29 (by decide) (by decide)) 14593 2104⟩)
(.branch 14596
(.leaf ⟨(.b 30 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 38 (by decide) (by decide)) 1594 2411⟩)
(.leaf ⟨(.b 30 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 37 (by decide) (by decide)) 14595 2373⟩))))
(.branch 14600
(.branch 14598
(.leaf ⟨(.b 30 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 36 (by decide) (by decide)) 14596 2336⟩)
(.branch 14599
(.leaf ⟨(.b 30 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 35 (by decide) (by decide)) 14597 2300⟩)
(.leaf ⟨(.b 30 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 34 (by decide) (by decide)) 14598 2265⟩)))
(.branch 14601
(.leaf ⟨(.b 30 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 30 33 (by decide) (by decide)) 14599 2231⟩)
(.branch 14602
(.leaf ⟨(.b 30 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 30 32 (by decide) (by decide)) 14600 2198⟩)
(.leaf ⟨(.b 30 31),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 30 31 (by decide) (by decide)) 14601 2166⟩)))))
(.branch 14609
(.branch 14606
(.branch 14604
(.leaf ⟨(.b 30 30),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 30 30 (by decide) (by decide)) 14602 2135⟩)
(.branch 14605
(.leaf ⟨(.b 31 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 38 (by decide) (by decide)) 1603 2412⟩)
(.leaf ⟨(.b 31 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 37 (by decide) (by decide)) 14604 2374⟩)))
(.branch 14607
(.leaf ⟨(.b 31 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 36 (by decide) (by decide)) 14605 2337⟩)
(.branch 14608
(.leaf ⟨(.b 31 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 35 (by decide) (by decide)) 14606 2301⟩)
(.leaf ⟨(.b 31 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 34 (by decide) (by decide)) 14607 2266⟩))))
(.branch 14612
(.branch 14610
(.leaf ⟨(.b 31 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 31 33 (by decide) (by decide)) 14608 2232⟩)
(.branch 14611
(.leaf ⟨(.b 31 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 31 32 (by decide) (by decide)) 14609 2199⟩)
(.leaf ⟨(.b 31 31),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 31 31 (by decide) (by decide)) 14610 2167⟩)))
(.branch 14613
(.leaf ⟨(.b 32 38),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 38 (by decide) (by decide)) 1611 2413⟩)
(.branch 14614
(.leaf ⟨(.b 32 37),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 37 (by decide) (by decide)) 14612 2375⟩)
(.leaf ⟨(.b 32 36),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 36 (by decide) (by decide)) 14613 2338⟩))))))
(.branch 14627
(.branch 14621
(.branch 14618
(.branch 14616
(.leaf ⟨(.b 32 35),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 35 (by decide) (by decide)) 14614 2302⟩)
(.branch 14617
(.leaf ⟨(.b 32 34),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 34 (by decide) (by decide)) 14615 2267⟩)
(.leaf ⟨(.b 32 33),5432701491323557047000000000000000000000000000000000000000000000000000,.step (.bPartition 32 33 (by decide) (by decide)) 14616 2233⟩)))
(.branch 14619
(.leaf ⟨(.b 32 32),134113711474136849930000000000000000000000000000000000000000000000000000,.step (.bPartition 32 32 (by decide) (by decide)) 14617 2200⟩)
(.branch 14620
(.leaf ⟨(.b 33 38),27511719225535299904900000000000000000000000000000000000000000000000000,.step (.bPartition 33 38 (by decide) (by decide)) 1618 2414⟩)
(.leaf ⟨(.b 33 37),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 33 37 (by decide) (by decide)) 14619 2376⟩))))
(.branch 14624
(.branch 14622
(.leaf ⟨(.b 33 36),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 33 36 (by decide) (by decide)) 14620 2339⟩)
(.branch 14623
(.leaf ⟨(.b 33 35),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 33 35 (by decide) (by decide)) 14621 2303⟩)
(.leaf ⟨(.b 33 34),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 33 34 (by decide) (by decide)) 14622 2268⟩)))
(.branch 14625
(.leaf ⟨(.b 33 33),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 33 33 (by decide) (by decide)) 14623 2234⟩)
(.branch 14626
(.leaf ⟨(.b 34 38),27511719225535299904900000000000000000000000000000000000000000000000000,.step (.bPartition 34 38 (by decide) (by decide)) 1624 2415⟩)
(.leaf ⟨(.b 34 37),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 34 37 (by decide) (by decide)) 14625 2377⟩)))))
(.branch 14633
(.branch 14630
(.branch 14628
(.leaf ⟨(.b 34 36),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 34 36 (by decide) (by decide)) 14626 2340⟩)
(.branch 14629
(.leaf ⟨(.b 34 35),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 34 35 (by decide) (by decide)) 14627 2304⟩)
(.leaf ⟨(.b 34 34),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 34 34 (by decide) (by decide)) 14628 2269⟩)))
(.branch 14631
(.leaf ⟨(.b 35 38),27511719225535299904900000000000000000000000000000000000000000000000000,.step (.bPartition 35 38 (by decide) (by decide)) 1629 2416⟩)
(.branch 14632
(.leaf ⟨(.b 35 37),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 35 37 (by decide) (by decide)) 14630 2378⟩)
(.leaf ⟨(.b 35 36),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 35 36 (by decide) (by decide)) 14631 2341⟩))))
(.branch 14636
(.branch 14634
(.leaf ⟨(.b 35 35),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 35 35 (by decide) (by decide)) 14632 2305⟩)
(.branch 14635
(.leaf ⟨(.b 36 38),27511719225535299904900000000000000000000000000000000000000000000000000,.step (.bPartition 36 38 (by decide) (by decide)) 1633 2417⟩)
(.leaf ⟨(.b 36 37),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 36 37 (by decide) (by decide)) 14634 2379⟩)))
(.branch 14638
(.branch 14637
(.leaf ⟨(.b 36 36),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 36 36 (by decide) (by decide)) 14635 2342⟩)
(.leaf ⟨(.b 37 38),27511719225535299904900000000000000000000000000000000000000000000000000,.step (.bPartition 37 38 (by decide) (by decide)) 1636 2418⟩))
(.branch 14639
(.leaf ⟨(.b 37 37),289676048622234984430000000000000000000000000000000000000000000000000000,.step (.bPartition 37 37 (by decide) (by decide)) 14637 2380⟩)
(.leaf ⟨(.b 38 38),382769536932502459012000000000000000000000000000000000000000000000000000,.step (.bPartition 38 38 (by decide) (by decide)) 1638 2419⟩)))))))))))
(.branch 15030
(.branch 14835
(.branch 14737
(.branch 14688
(.branch 14664
(.branch 14652
(.branch 14646
(.branch 14643
(.branch 14641
(.leaf ⟨(.a 1 1),1865036319175702176328000000000000000000000000000000000000000000000000,.step (.aPartition 0 1 (by decide)) 1 2420⟩)
(.branch 14642
(.leaf ⟨(.a 1 2),59055514859764786074000000000000000000000000000000000000000000000000,.step (.aPartition 0 2 (by decide)) 2 2421⟩)
(.leaf ⟨(.a 2 2),809387291765886661574000000000000000000000000000000000000000000000000,.step (.aPartition 1 2 (by decide)) 14641 2459⟩)))
(.branch 14644
(.leaf ⟨(.a 1 3),58930544013480260000000000000000000000000000000000000000000000000000,.step (.aPartition 0 3 (by decide)) 3 2422⟩)
(.branch 14645
(.leaf ⟨(.a 2 3),586543949203432360000000000000000000000000000000000000000000000000000,.step (.aPartition 1 3 (by decide)) 14643 2460⟩)
(.leaf ⟨(.a 3 3),586543949203432360000000000000000000000000000000000000000000000000000,.step (.aPartition 2 3 (by decide)) 14644 2497⟩))))
(.branch 14649
(.branch 14647
(.leaf ⟨(.a 1 4),58930544013480260000000000000000000000000000000000000000000000000000,.step (.aPartition 0 4 (by decide)) 4 2423⟩)
(.branch 14648
(.leaf ⟨(.a 2 4),586543949203432360000000000000000000000000000000000000000000000000000,.step (.aPartition 1 4 (by decide)) 14646 2461⟩)
(.leaf ⟨(.a 3 4),586543949203432360000000000000000000000000000000000000000000000000000,.step (.aPartition 2 4 (by decide)) 14647 2498⟩)))
(.branch 14650
(.leaf ⟨(.a 4 4),586543949203432360000000000000000000000000000000000000000000000000000,.step (.aPartition 3 4 (by decide)) 14648 2534⟩)
(.branch 14651
(.leaf ⟨(.a 1 5),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 5 (by decide)) 5 2424⟩)
(.leaf ⟨(.a 2 5),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 1 5 (by decide)) 14650 2462⟩)))))
(.branch 14658
(.branch 14655
(.branch 14653
(.leaf ⟨(.a 3 5),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 5 (by decide)) 14651 2499⟩)
(.branch 14654
(.leaf ⟨(.a 4 5),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 5 (by decide)) 14652 2535⟩)
(.leaf ⟨(.a 5 5),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 5 (by decide)) 14653 2570⟩)))
(.branch 14656
(.leaf ⟨(.a 1 6),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 6 (by decide)) 6 2425⟩)
(.branch 14657
(.leaf ⟨(.a 2 6),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 6 (by decide)) 14655 2463⟩)
(.leaf ⟨(.a 3 6),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 6 (by decide)) 14656 2500⟩))))
(.branch 14661
(.branch 14659
(.leaf ⟨(.a 4 6),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 6 (by decide)) 14657 2536⟩)
(.branch 14660
(.leaf ⟨(.a 5 6),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 6 (by decide)) 14658 2571⟩)
(.leaf ⟨(.a 6 6),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 6 (by decide)) 14659 2605⟩)))
(.branch 14662
(.leaf ⟨(.a 1 7),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 7 (by decide)) 7 2426⟩)
(.branch 14663
(.leaf ⟨(.a 2 7),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 7 (by decide)) 14661 2464⟩)
(.leaf ⟨(.a 3 7),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 7 (by decide)) 14662 2501⟩))))))
(.branch 14676
(.branch 14670
(.branch 14667
(.branch 14665
(.leaf ⟨(.a 4 7),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 7 (by decide)) 14663 2537⟩)
(.branch 14666
(.leaf ⟨(.a 5 7),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 7 (by decide)) 14664 2572⟩)
(.leaf ⟨(.a 6 7),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 7 (by decide)) 14665 2606⟩)))
(.branch 14668
(.leaf ⟨(.a 7 7),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 7 (by decide)) 14666 2639⟩)
(.branch 14669
(.leaf ⟨(.a 1 8),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 8 (by decide)) 8 2427⟩)
(.leaf ⟨(.a 2 8),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 8 (by decide)) 14668 2465⟩))))
(.branch 14673
(.branch 14671
(.leaf ⟨(.a 3 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 8 (by decide)) 14669 2502⟩)
(.branch 14672
(.leaf ⟨(.a 4 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 8 (by decide)) 14670 2538⟩)
(.leaf ⟨(.a 5 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 8 (by decide)) 14671 2573⟩)))
(.branch 14674
(.leaf ⟨(.a 6 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 8 (by decide)) 14672 2607⟩)
(.branch 14675
(.leaf ⟨(.a 7 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 8 (by decide)) 14673 2640⟩)
(.leaf ⟨(.a 8 8),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 8 (by decide)) 14674 2672⟩)))))
(.branch 14682
(.branch 14679
(.branch 14677
(.leaf ⟨(.a 1 9),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 9 (by decide)) 9 2428⟩)
(.branch 14678
(.leaf ⟨(.a 2 9),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 9 (by decide)) 14676 2466⟩)
(.leaf ⟨(.a 3 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 9 (by decide)) 14677 2503⟩)))
(.branch 14680
(.leaf ⟨(.a 4 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 9 (by decide)) 14678 2539⟩)
(.branch 14681
(.leaf ⟨(.a 5 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 9 (by decide)) 14679 2574⟩)
(.leaf ⟨(.a 6 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 9 (by decide)) 14680 2608⟩))))
(.branch 14685
(.branch 14683
(.leaf ⟨(.a 7 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 9 (by decide)) 14681 2641⟩)
(.branch 14684
(.leaf ⟨(.a 8 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 9 (by decide)) 14682 2673⟩)
(.leaf ⟨(.a 9 9),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 9 (by decide)) 14683 2704⟩)))
(.branch 14686
(.leaf ⟨(.a 1 10),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 10 (by decide)) 10 2429⟩)
(.branch 14687
(.leaf ⟨(.a 2 10),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 10 (by decide)) 14685 2467⟩)
(.leaf ⟨(.a 3 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 10 (by decide)) 14686 2504⟩)))))))
(.branch 14712
(.branch 14700
(.branch 14694
(.branch 14691
(.branch 14689
(.leaf ⟨(.a 4 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 10 (by decide)) 14687 2540⟩)
(.branch 14690
(.leaf ⟨(.a 5 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 10 (by decide)) 14688 2575⟩)
(.leaf ⟨(.a 6 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 10 (by decide)) 14689 2609⟩)))
(.branch 14692
(.leaf ⟨(.a 7 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 10 (by decide)) 14690 2642⟩)
(.branch 14693
(.leaf ⟨(.a 8 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 10 (by decide)) 14691 2674⟩)
(.leaf ⟨(.a 9 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 10 (by decide)) 14692 2705⟩))))
(.branch 14697
(.branch 14695
(.leaf ⟨(.a 10 10),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 10 (by decide)) 14693 2735⟩)
(.branch 14696
(.leaf ⟨(.a 1 11),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 11 (by decide)) 11 2430⟩)
(.leaf ⟨(.a 2 11),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 11 (by decide)) 14695 2468⟩)))
(.branch 14698
(.leaf ⟨(.a 3 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 11 (by decide)) 14696 2505⟩)
(.branch 14699
(.leaf ⟨(.a 4 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 11 (by decide)) 14697 2541⟩)
(.leaf ⟨(.a 5 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 11 (by decide)) 14698 2576⟩)))))
(.branch 14706
(.branch 14703
(.branch 14701
(.leaf ⟨(.a 6 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 11 (by decide)) 14699 2610⟩)
(.branch 14702
(.leaf ⟨(.a 7 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 11 (by decide)) 14700 2643⟩)
(.leaf ⟨(.a 8 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 11 (by decide)) 14701 2675⟩)))
(.branch 14704
(.leaf ⟨(.a 9 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 11 (by decide)) 14702 2706⟩)
(.branch 14705
(.leaf ⟨(.a 10 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 11 (by decide)) 14703 2736⟩)
(.leaf ⟨(.a 11 11),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 11 (by decide)) 14704 2765⟩))))
(.branch 14709
(.branch 14707
(.leaf ⟨(.a 1 12),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 12 (by decide)) 12 2431⟩)
(.branch 14708
(.leaf ⟨(.a 2 12),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 12 (by decide)) 14706 2469⟩)
(.leaf ⟨(.a 3 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 12 (by decide)) 14707 2506⟩)))
(.branch 14710
(.leaf ⟨(.a 4 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 12 (by decide)) 14708 2542⟩)
(.branch 14711
(.leaf ⟨(.a 5 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 12 (by decide)) 14709 2577⟩)
(.leaf ⟨(.a 6 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 12 (by decide)) 14710 2611⟩))))))
(.branch 14724
(.branch 14718
(.branch 14715
(.branch 14713
(.leaf ⟨(.a 7 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 12 (by decide)) 14711 2644⟩)
(.branch 14714
(.leaf ⟨(.a 8 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 12 (by decide)) 14712 2676⟩)
(.leaf ⟨(.a 9 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 12 (by decide)) 14713 2707⟩)))
(.branch 14716
(.leaf ⟨(.a 10 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 12 (by decide)) 14714 2737⟩)
(.branch 14717
(.leaf ⟨(.a 11 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 12 (by decide)) 14715 2766⟩)
(.leaf ⟨(.a 12 12),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 12 (by decide)) 14716 2794⟩))))
(.branch 14721
(.branch 14719
(.leaf ⟨(.a 1 13),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 13 (by decide)) 13 2432⟩)
(.branch 14720
(.leaf ⟨(.a 2 13),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 13 (by decide)) 14718 2470⟩)
(.leaf ⟨(.a 3 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 13 (by decide)) 14719 2507⟩)))
(.branch 14722
(.leaf ⟨(.a 4 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 13 (by decide)) 14720 2543⟩)
(.branch 14723
(.leaf ⟨(.a 5 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 13 (by decide)) 14721 2578⟩)
(.leaf ⟨(.a 6 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 13 (by decide)) 14722 2612⟩)))))
(.branch 14730
(.branch 14727
(.branch 14725
(.leaf ⟨(.a 7 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 13 (by decide)) 14723 2645⟩)
(.branch 14726
(.leaf ⟨(.a 8 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 13 (by decide)) 14724 2677⟩)
(.leaf ⟨(.a 9 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 13 (by decide)) 14725 2708⟩)))
(.branch 14728
(.leaf ⟨(.a 10 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 13 (by decide)) 14726 2738⟩)
(.branch 14729
(.leaf ⟨(.a 11 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 13 (by decide)) 14727 2767⟩)
(.leaf ⟨(.a 12 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 13 (by decide)) 14728 2795⟩))))
(.branch 14733
(.branch 14731
(.leaf ⟨(.a 13 13),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 13 (by decide)) 14729 2822⟩)
(.branch 14732
(.leaf ⟨(.a 1 14),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 14 (by decide)) 14 2433⟩)
(.leaf ⟨(.a 2 14),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 14 (by decide)) 14731 2471⟩)))
(.branch 14735
(.branch 14734
(.leaf ⟨(.a 3 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 14 (by decide)) 14732 2508⟩)
(.leaf ⟨(.a 4 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 14 (by decide)) 14733 2544⟩))
(.branch 14736
(.leaf ⟨(.a 5 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 14 (by decide)) 14734 2579⟩)
(.leaf ⟨(.a 6 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 14 (by decide)) 14735 2613⟩))))))))
(.branch 14786
(.branch 14761
(.branch 14749
(.branch 14743
(.branch 14740
(.branch 14738
(.leaf ⟨(.a 7 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 14 (by decide)) 14736 2646⟩)
(.branch 14739
(.leaf ⟨(.a 8 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 14 (by decide)) 14737 2678⟩)
(.leaf ⟨(.a 9 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 14 (by decide)) 14738 2709⟩)))
(.branch 14741
(.leaf ⟨(.a 10 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 14 (by decide)) 14739 2739⟩)
(.branch 14742
(.leaf ⟨(.a 11 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 14 (by decide)) 14740 2768⟩)
(.leaf ⟨(.a 12 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 14 (by decide)) 14741 2796⟩))))
(.branch 14746
(.branch 14744
(.leaf ⟨(.a 13 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 14 (by decide)) 14742 2823⟩)
(.branch 14745
(.leaf ⟨(.a 14 14),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 14 (by decide)) 14743 2849⟩)
(.leaf ⟨(.a 1 15),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 15 (by decide)) 15 2434⟩)))
(.branch 14747
(.leaf ⟨(.a 2 15),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 15 (by decide)) 14745 2472⟩)
(.branch 14748
(.leaf ⟨(.a 3 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 15 (by decide)) 14746 2509⟩)
(.leaf ⟨(.a 4 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 15 (by decide)) 14747 2545⟩)))))
(.branch 14755
(.branch 14752
(.branch 14750
(.leaf ⟨(.a 5 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 15 (by decide)) 14748 2580⟩)
(.branch 14751
(.leaf ⟨(.a 6 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 15 (by decide)) 14749 2614⟩)
(.leaf ⟨(.a 7 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 15 (by decide)) 14750 2647⟩)))
(.branch 14753
(.leaf ⟨(.a 8 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 15 (by decide)) 14751 2679⟩)
(.branch 14754
(.leaf ⟨(.a 9 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 15 (by decide)) 14752 2710⟩)
(.leaf ⟨(.a 10 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 15 (by decide)) 14753 2740⟩))))
(.branch 14758
(.branch 14756
(.leaf ⟨(.a 11 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 15 (by decide)) 14754 2769⟩)
(.branch 14757
(.leaf ⟨(.a 12 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 15 (by decide)) 14755 2797⟩)
(.leaf ⟨(.a 13 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 15 (by decide)) 14756 2824⟩)))
(.branch 14759
(.leaf ⟨(.a 14 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 15 (by decide)) 14757 2850⟩)
(.branch 14760
(.leaf ⟨(.a 15 15),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 15 (by decide)) 14758 2875⟩)
(.leaf ⟨(.a 1 16),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 16 (by decide)) 16 2435⟩))))))
(.branch 14773
(.branch 14767
(.branch 14764
(.branch 14762
(.leaf ⟨(.a 2 16),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 16 (by decide)) 14760 2473⟩)
(.branch 14763
(.leaf ⟨(.a 3 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 16 (by decide)) 14761 2510⟩)
(.leaf ⟨(.a 4 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 16 (by decide)) 14762 2546⟩)))
(.branch 14765
(.leaf ⟨(.a 5 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 16 (by decide)) 14763 2581⟩)
(.branch 14766
(.leaf ⟨(.a 6 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 16 (by decide)) 14764 2615⟩)
(.leaf ⟨(.a 7 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 16 (by decide)) 14765 2648⟩))))
(.branch 14770
(.branch 14768
(.leaf ⟨(.a 8 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 16 (by decide)) 14766 2680⟩)
(.branch 14769
(.leaf ⟨(.a 9 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 16 (by decide)) 14767 2711⟩)
(.leaf ⟨(.a 10 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 16 (by decide)) 14768 2741⟩)))
(.branch 14771
(.leaf ⟨(.a 11 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 16 (by decide)) 14769 2770⟩)
(.branch 14772
(.leaf ⟨(.a 12 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 16 (by decide)) 14770 2798⟩)
(.leaf ⟨(.a 13 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 16 (by decide)) 14771 2825⟩)))))
(.branch 14779
(.branch 14776
(.branch 14774
(.leaf ⟨(.a 14 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 16 (by decide)) 14772 2851⟩)
(.branch 14775
(.leaf ⟨(.a 15 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 16 (by decide)) 14773 2876⟩)
(.leaf ⟨(.a 16 16),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 16 (by decide)) 14774 2900⟩)))
(.branch 14777
(.leaf ⟨(.a 1 17),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 17 (by decide)) 17 2436⟩)
(.branch 14778
(.leaf ⟨(.a 2 17),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 17 (by decide)) 14776 2474⟩)
(.leaf ⟨(.a 3 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 17 (by decide)) 14777 2511⟩))))
(.branch 14782
(.branch 14780
(.leaf ⟨(.a 4 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 17 (by decide)) 14778 2547⟩)
(.branch 14781
(.leaf ⟨(.a 5 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 17 (by decide)) 14779 2582⟩)
(.leaf ⟨(.a 6 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 17 (by decide)) 14780 2616⟩)))
(.branch 14784
(.branch 14783
(.leaf ⟨(.a 7 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 17 (by decide)) 14781 2649⟩)
(.leaf ⟨(.a 8 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 17 (by decide)) 14782 2681⟩))
(.branch 14785
(.leaf ⟨(.a 9 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 17 (by decide)) 14783 2712⟩)
(.leaf ⟨(.a 10 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 17 (by decide)) 14784 2742⟩)))))))
(.branch 14810
(.branch 14798
(.branch 14792
(.branch 14789
(.branch 14787
(.leaf ⟨(.a 11 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 17 (by decide)) 14785 2771⟩)
(.branch 14788
(.leaf ⟨(.a 12 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 17 (by decide)) 14786 2799⟩)
(.leaf ⟨(.a 13 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 17 (by decide)) 14787 2826⟩)))
(.branch 14790
(.leaf ⟨(.a 14 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 17 (by decide)) 14788 2852⟩)
(.branch 14791
(.leaf ⟨(.a 15 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 17 (by decide)) 14789 2877⟩)
(.leaf ⟨(.a 16 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 17 (by decide)) 14790 2901⟩))))
(.branch 14795
(.branch 14793
(.leaf ⟨(.a 17 17),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 17 (by decide)) 14791 2924⟩)
(.branch 14794
(.leaf ⟨(.a 1 18),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 18 (by decide)) 18 2437⟩)
(.leaf ⟨(.a 2 18),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 18 (by decide)) 14793 2475⟩)))
(.branch 14796
(.leaf ⟨(.a 3 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 18 (by decide)) 14794 2512⟩)
(.branch 14797
(.leaf ⟨(.a 4 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 18 (by decide)) 14795 2548⟩)
(.leaf ⟨(.a 5 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 18 (by decide)) 14796 2583⟩)))))
(.branch 14804
(.branch 14801
(.branch 14799
(.leaf ⟨(.a 6 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 18 (by decide)) 14797 2617⟩)
(.branch 14800
(.leaf ⟨(.a 7 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 18 (by decide)) 14798 2650⟩)
(.leaf ⟨(.a 8 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 18 (by decide)) 14799 2682⟩)))
(.branch 14802
(.leaf ⟨(.a 9 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 18 (by decide)) 14800 2713⟩)
(.branch 14803
(.leaf ⟨(.a 10 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 18 (by decide)) 14801 2743⟩)
(.leaf ⟨(.a 11 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 18 (by decide)) 14802 2772⟩))))
(.branch 14807
(.branch 14805
(.leaf ⟨(.a 12 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 18 (by decide)) 14803 2800⟩)
(.branch 14806
(.leaf ⟨(.a 13 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 18 (by decide)) 14804 2827⟩)
(.leaf ⟨(.a 14 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 18 (by decide)) 14805 2853⟩)))
(.branch 14808
(.leaf ⟨(.a 15 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 18 (by decide)) 14806 2878⟩)
(.branch 14809
(.leaf ⟨(.a 16 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 18 (by decide)) 14807 2902⟩)
(.leaf ⟨(.a 17 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 18 (by decide)) 14808 2925⟩))))))
(.branch 14822
(.branch 14816
(.branch 14813
(.branch 14811
(.leaf ⟨(.a 18 18),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 18 (by decide)) 14809 2947⟩)
(.branch 14812
(.leaf ⟨(.a 1 19),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 19 (by decide)) 19 2438⟩)
(.leaf ⟨(.a 2 19),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 19 (by decide)) 14811 2476⟩)))
(.branch 14814
(.leaf ⟨(.a 3 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 19 (by decide)) 14812 2513⟩)
(.branch 14815
(.leaf ⟨(.a 4 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 19 (by decide)) 14813 2549⟩)
(.leaf ⟨(.a 5 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 19 (by decide)) 14814 2584⟩))))
(.branch 14819
(.branch 14817
(.leaf ⟨(.a 6 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 19 (by decide)) 14815 2618⟩)
(.branch 14818
(.leaf ⟨(.a 7 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 19 (by decide)) 14816 2651⟩)
(.leaf ⟨(.a 8 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 19 (by decide)) 14817 2683⟩)))
(.branch 14820
(.leaf ⟨(.a 9 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 19 (by decide)) 14818 2714⟩)
(.branch 14821
(.leaf ⟨(.a 10 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 19 (by decide)) 14819 2744⟩)
(.leaf ⟨(.a 11 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 19 (by decide)) 14820 2773⟩)))))
(.branch 14828
(.branch 14825
(.branch 14823
(.leaf ⟨(.a 12 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 19 (by decide)) 14821 2801⟩)
(.branch 14824
(.leaf ⟨(.a 13 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 19 (by decide)) 14822 2828⟩)
(.leaf ⟨(.a 14 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 19 (by decide)) 14823 2854⟩)))
(.branch 14826
(.leaf ⟨(.a 15 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 19 (by decide)) 14824 2879⟩)
(.branch 14827
(.leaf ⟨(.a 16 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 19 (by decide)) 14825 2903⟩)
(.leaf ⟨(.a 17 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 19 (by decide)) 14826 2926⟩))))
(.branch 14831
(.branch 14829
(.leaf ⟨(.a 18 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 19 (by decide)) 14827 2948⟩)
(.branch 14830
(.leaf ⟨(.a 19 19),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 19 (by decide)) 14828 2969⟩)
(.leaf ⟨(.a 1 20),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 20 (by decide)) 20 2439⟩)))
(.branch 14833
(.branch 14832
(.leaf ⟨(.a 2 20),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 20 (by decide)) 14830 2477⟩)
(.leaf ⟨(.a 3 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 20 (by decide)) 14831 2514⟩))
(.branch 14834
(.leaf ⟨(.a 4 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 20 (by decide)) 14832 2550⟩)
(.leaf ⟨(.a 5 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 20 (by decide)) 14833 2585⟩)))))))))
(.branch 14932
(.branch 14883
(.branch 14859
(.branch 14847
(.branch 14841
(.branch 14838
(.branch 14836
(.leaf ⟨(.a 6 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 20 (by decide)) 14834 2619⟩)
(.branch 14837
(.leaf ⟨(.a 7 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 20 (by decide)) 14835 2652⟩)
(.leaf ⟨(.a 8 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 20 (by decide)) 14836 2684⟩)))
(.branch 14839
(.leaf ⟨(.a 9 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 20 (by decide)) 14837 2715⟩)
(.branch 14840
(.leaf ⟨(.a 10 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 20 (by decide)) 14838 2745⟩)
(.leaf ⟨(.a 11 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 20 (by decide)) 14839 2774⟩))))
(.branch 14844
(.branch 14842
(.leaf ⟨(.a 12 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 20 (by decide)) 14840 2802⟩)
(.branch 14843
(.leaf ⟨(.a 13 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 20 (by decide)) 14841 2829⟩)
(.leaf ⟨(.a 14 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 20 (by decide)) 14842 2855⟩)))
(.branch 14845
(.leaf ⟨(.a 15 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 20 (by decide)) 14843 2880⟩)
(.branch 14846
(.leaf ⟨(.a 16 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 20 (by decide)) 14844 2904⟩)
(.leaf ⟨(.a 17 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 20 (by decide)) 14845 2927⟩)))))
(.branch 14853
(.branch 14850
(.branch 14848
(.leaf ⟨(.a 18 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 20 (by decide)) 14846 2949⟩)
(.branch 14849
(.leaf ⟨(.a 19 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 20 (by decide)) 14847 2970⟩)
(.leaf ⟨(.a 20 20),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 19 20 (by decide)) 14848 2990⟩)))
(.branch 14851
(.leaf ⟨(.a 1 21),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 21 (by decide)) 21 2440⟩)
(.branch 14852
(.leaf ⟨(.a 2 21),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 21 (by decide)) 14850 2478⟩)
(.leaf ⟨(.a 3 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 21 (by decide)) 14851 2515⟩))))
(.branch 14856
(.branch 14854
(.leaf ⟨(.a 4 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 21 (by decide)) 14852 2551⟩)
(.branch 14855
(.leaf ⟨(.a 5 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 21 (by decide)) 14853 2586⟩)
(.leaf ⟨(.a 6 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 21 (by decide)) 14854 2620⟩)))
(.branch 14857
(.leaf ⟨(.a 7 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 21 (by decide)) 14855 2653⟩)
(.branch 14858
(.leaf ⟨(.a 8 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 21 (by decide)) 14856 2685⟩)
(.leaf ⟨(.a 9 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 21 (by decide)) 14857 2716⟩))))))
(.branch 14871
(.branch 14865
(.branch 14862
(.branch 14860
(.leaf ⟨(.a 10 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 21 (by decide)) 14858 2746⟩)
(.branch 14861
(.leaf ⟨(.a 11 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 21 (by decide)) 14859 2775⟩)
(.leaf ⟨(.a 12 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 21 (by decide)) 14860 2803⟩)))
(.branch 14863
(.leaf ⟨(.a 13 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 21 (by decide)) 14861 2830⟩)
(.branch 14864
(.leaf ⟨(.a 14 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 21 (by decide)) 14862 2856⟩)
(.leaf ⟨(.a 15 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 21 (by decide)) 14863 2881⟩))))
(.branch 14868
(.branch 14866
(.leaf ⟨(.a 16 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 21 (by decide)) 14864 2905⟩)
(.branch 14867
(.leaf ⟨(.a 17 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 21 (by decide)) 14865 2928⟩)
(.leaf ⟨(.a 18 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 21 (by decide)) 14866 2950⟩)))
(.branch 14869
(.leaf ⟨(.a 19 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 21 (by decide)) 14867 2971⟩)
(.branch 14870
(.leaf ⟨(.a 20 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 19 21 (by decide)) 14868 2991⟩)
(.leaf ⟨(.a 21 21),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 20 21 (by decide)) 14869 3010⟩)))))
(.branch 14877
(.branch 14874
(.branch 14872
(.leaf ⟨(.a 1 22),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 22 (by decide)) 22 2441⟩)
(.branch 14873
(.leaf ⟨(.a 2 22),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 22 (by decide)) 14871 2479⟩)
(.leaf ⟨(.a 3 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 22 (by decide)) 14872 2516⟩)))
(.branch 14875
(.leaf ⟨(.a 4 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 22 (by decide)) 14873 2552⟩)
(.branch 14876
(.leaf ⟨(.a 5 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 22 (by decide)) 14874 2587⟩)
(.leaf ⟨(.a 6 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 22 (by decide)) 14875 2621⟩))))
(.branch 14880
(.branch 14878
(.leaf ⟨(.a 7 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 22 (by decide)) 14876 2654⟩)
(.branch 14879
(.leaf ⟨(.a 8 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 22 (by decide)) 14877 2686⟩)
(.leaf ⟨(.a 9 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 22 (by decide)) 14878 2717⟩)))
(.branch 14881
(.leaf ⟨(.a 10 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 22 (by decide)) 14879 2747⟩)
(.branch 14882
(.leaf ⟨(.a 11 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 22 (by decide)) 14880 2776⟩)
(.leaf ⟨(.a 12 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 22 (by decide)) 14881 2804⟩)))))))
(.branch 14907
(.branch 14895
(.branch 14889
(.branch 14886
(.branch 14884
(.leaf ⟨(.a 13 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 22 (by decide)) 14882 2831⟩)
(.branch 14885
(.leaf ⟨(.a 14 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 22 (by decide)) 14883 2857⟩)
(.leaf ⟨(.a 15 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 22 (by decide)) 14884 2882⟩)))
(.branch 14887
(.leaf ⟨(.a 16 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 22 (by decide)) 14885 2906⟩)
(.branch 14888
(.leaf ⟨(.a 17 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 22 (by decide)) 14886 2929⟩)
(.leaf ⟨(.a 18 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 22 (by decide)) 14887 2951⟩))))
(.branch 14892
(.branch 14890
(.leaf ⟨(.a 19 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 22 (by decide)) 14888 2972⟩)
(.branch 14891
(.leaf ⟨(.a 20 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 19 22 (by decide)) 14889 2992⟩)
(.leaf ⟨(.a 21 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 20 22 (by decide)) 14890 3011⟩)))
(.branch 14893
(.leaf ⟨(.a 22 22),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 21 22 (by decide)) 14891 3029⟩)
(.branch 14894
(.leaf ⟨(.a 1 23),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 23 (by decide)) 23 2442⟩)
(.leaf ⟨(.a 2 23),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 23 (by decide)) 14893 2480⟩)))))
(.branch 14901
(.branch 14898
(.branch 14896
(.leaf ⟨(.a 3 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 23 (by decide)) 14894 2517⟩)
(.branch 14897
(.leaf ⟨(.a 4 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 23 (by decide)) 14895 2553⟩)
(.leaf ⟨(.a 5 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 23 (by decide)) 14896 2588⟩)))
(.branch 14899
(.leaf ⟨(.a 6 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 23 (by decide)) 14897 2622⟩)
(.branch 14900
(.leaf ⟨(.a 7 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 23 (by decide)) 14898 2655⟩)
(.leaf ⟨(.a 8 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 23 (by decide)) 14899 2687⟩))))
(.branch 14904
(.branch 14902
(.leaf ⟨(.a 9 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 23 (by decide)) 14900 2718⟩)
(.branch 14903
(.leaf ⟨(.a 10 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 23 (by decide)) 14901 2748⟩)
(.leaf ⟨(.a 11 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 23 (by decide)) 14902 2777⟩)))
(.branch 14905
(.leaf ⟨(.a 12 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 23 (by decide)) 14903 2805⟩)
(.branch 14906
(.leaf ⟨(.a 13 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 23 (by decide)) 14904 2832⟩)
(.leaf ⟨(.a 14 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 23 (by decide)) 14905 2858⟩))))))
(.branch 14919
(.branch 14913
(.branch 14910
(.branch 14908
(.leaf ⟨(.a 15 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 23 (by decide)) 14906 2883⟩)
(.branch 14909
(.leaf ⟨(.a 16 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 23 (by decide)) 14907 2907⟩)
(.leaf ⟨(.a 17 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 23 (by decide)) 14908 2930⟩)))
(.branch 14911
(.leaf ⟨(.a 18 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 23 (by decide)) 14909 2952⟩)
(.branch 14912
(.leaf ⟨(.a 19 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 23 (by decide)) 14910 2973⟩)
(.leaf ⟨(.a 20 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 19 23 (by decide)) 14911 2993⟩))))
(.branch 14916
(.branch 14914
(.leaf ⟨(.a 21 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 20 23 (by decide)) 14912 3012⟩)
(.branch 14915
(.leaf ⟨(.a 22 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 21 23 (by decide)) 14913 3030⟩)
(.leaf ⟨(.a 23 23),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 22 23 (by decide)) 14914 3047⟩)))
(.branch 14917
(.leaf ⟨(.a 1 24),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 0 24 (by decide)) 24 2443⟩)
(.branch 14918
(.leaf ⟨(.a 2 24),392765516894224804000000000000000000000000000000000000000000000000,.step (.aPartition 1 24 (by decide)) 14916 2481⟩)
(.leaf ⟨(.a 3 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 2 24 (by decide)) 14917 2518⟩)))))
(.branch 14925
(.branch 14922
(.branch 14920
(.leaf ⟨(.a 4 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 3 24 (by decide)) 14918 2554⟩)
(.branch 14921
(.leaf ⟨(.a 5 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 4 24 (by decide)) 14919 2589⟩)
(.leaf ⟨(.a 6 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 5 24 (by decide)) 14920 2623⟩)))
(.branch 14923
(.leaf ⟨(.a 7 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 6 24 (by decide)) 14921 2656⟩)
(.branch 14924
(.leaf ⟨(.a 8 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 7 24 (by decide)) 14922 2688⟩)
(.leaf ⟨(.a 9 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 8 24 (by decide)) 14923 2719⟩))))
(.branch 14928
(.branch 14926
(.leaf ⟨(.a 10 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 9 24 (by decide)) 14924 2749⟩)
(.branch 14927
(.leaf ⟨(.a 11 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 10 24 (by decide)) 14925 2778⟩)
(.leaf ⟨(.a 12 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 11 24 (by decide)) 14926 2806⟩)))
(.branch 14930
(.branch 14929
(.leaf ⟨(.a 13 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 12 24 (by decide)) 14927 2833⟩)
(.leaf ⟨(.a 14 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 13 24 (by decide)) 14928 2859⟩))
(.branch 14931
(.leaf ⟨(.a 15 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 14 24 (by decide)) 14929 2884⟩)
(.leaf ⟨(.a 16 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 15 24 (by decide)) 14930 2908⟩))))))))
(.branch 14981
(.branch 14956
(.branch 14944
(.branch 14938
(.branch 14935
(.branch 14933
(.leaf ⟨(.a 17 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 16 24 (by decide)) 14931 2931⟩)
(.branch 14934
(.leaf ⟨(.a 18 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 17 24 (by decide)) 14932 2953⟩)
(.leaf ⟨(.a 19 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 18 24 (by decide)) 14933 2974⟩)))
(.branch 14936
(.leaf ⟨(.a 20 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 19 24 (by decide)) 14934 2994⟩)
(.branch 14937
(.leaf ⟨(.a 21 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 20 24 (by decide)) 14935 3013⟩)
(.leaf ⟨(.a 22 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 21 24 (by decide)) 14936 3031⟩))))
(.branch 14941
(.branch 14939
(.leaf ⟨(.a 23 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 22 24 (by decide)) 14937 3048⟩)
(.branch 14940
(.leaf ⟨(.a 24 24),201400895842614467394000000000000000000000000000000000000000000000000,.step (.aPartition 23 24 (by decide)) 14938 3064⟩)
(.leaf ⟨(.a 1 25),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 25 (by decide)) 25 2444⟩)))
(.branch 14942
(.leaf ⟨(.a 2 25),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 25 (by decide)) 14940 2482⟩)
(.branch 14943
(.leaf ⟨(.a 3 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 25 (by decide)) 14941 2519⟩)
(.leaf ⟨(.a 4 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 25 (by decide)) 14942 2555⟩)))))
(.branch 14950
(.branch 14947
(.branch 14945
(.leaf ⟨(.a 5 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 25 (by decide)) 14943 2590⟩)
(.branch 14946
(.leaf ⟨(.a 6 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 25 (by decide)) 14944 2624⟩)
(.leaf ⟨(.a 7 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 25 (by decide)) 14945 2657⟩)))
(.branch 14948
(.leaf ⟨(.a 8 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 25 (by decide)) 14946 2689⟩)
(.branch 14949
(.leaf ⟨(.a 9 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 25 (by decide)) 14947 2720⟩)
(.leaf ⟨(.a 10 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 25 (by decide)) 14948 2750⟩))))
(.branch 14953
(.branch 14951
(.leaf ⟨(.a 11 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 25 (by decide)) 14949 2779⟩)
(.branch 14952
(.leaf ⟨(.a 12 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 25 (by decide)) 14950 2807⟩)
(.leaf ⟨(.a 13 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 25 (by decide)) 14951 2834⟩)))
(.branch 14954
(.leaf ⟨(.a 14 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 25 (by decide)) 14952 2860⟩)
(.branch 14955
(.leaf ⟨(.a 15 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 25 (by decide)) 14953 2885⟩)
(.leaf ⟨(.a 16 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 25 (by decide)) 14954 2909⟩))))))
(.branch 14968
(.branch 14962
(.branch 14959
(.branch 14957
(.leaf ⟨(.a 17 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 25 (by decide)) 14955 2932⟩)
(.branch 14958
(.leaf ⟨(.a 18 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 25 (by decide)) 14956 2954⟩)
(.leaf ⟨(.a 19 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 25 (by decide)) 14957 2975⟩)))
(.branch 14960
(.leaf ⟨(.a 20 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 25 (by decide)) 14958 2995⟩)
(.branch 14961
(.leaf ⟨(.a 21 25),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 25 (by decide)) 14959 3014⟩)
(.leaf ⟨(.a 22 25),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 21 25 (by decide)) 14960 3032⟩))))
(.branch 14965
(.branch 14963
(.leaf ⟨(.a 23 25),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 22 25 (by decide)) 14961 3049⟩)
(.branch 14964
(.leaf ⟨(.a 24 25),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 23 25 (by decide)) 14962 3065⟩)
(.leaf ⟨(.a 25 25),199308131046287461187290000000000000000000000000000000000000000000000,.step (.aPartition 24 25 (by decide)) 14963 3080⟩)))
(.branch 14966
(.leaf ⟨(.a 1 26),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 26 (by decide)) 26 2445⟩)
(.branch 14967
(.leaf ⟨(.a 2 26),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 26 (by decide)) 14965 2483⟩)
(.leaf ⟨(.a 3 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 26 (by decide)) 14966 2520⟩)))))
(.branch 14974
(.branch 14971
(.branch 14969
(.leaf ⟨(.a 4 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 26 (by decide)) 14967 2556⟩)
(.branch 14970
(.leaf ⟨(.a 5 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 26 (by decide)) 14968 2591⟩)
(.leaf ⟨(.a 6 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 26 (by decide)) 14969 2625⟩)))
(.branch 14972
(.leaf ⟨(.a 7 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 26 (by decide)) 14970 2658⟩)
(.branch 14973
(.leaf ⟨(.a 8 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 26 (by decide)) 14971 2690⟩)
(.leaf ⟨(.a 9 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 26 (by decide)) 14972 2721⟩))))
(.branch 14977
(.branch 14975
(.leaf ⟨(.a 10 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 26 (by decide)) 14973 2751⟩)
(.branch 14976
(.leaf ⟨(.a 11 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 26 (by decide)) 14974 2780⟩)
(.leaf ⟨(.a 12 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 26 (by decide)) 14975 2808⟩)))
(.branch 14979
(.branch 14978
(.leaf ⟨(.a 13 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 26 (by decide)) 14976 2835⟩)
(.leaf ⟨(.a 14 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 26 (by decide)) 14977 2861⟩))
(.branch 14980
(.leaf ⟨(.a 15 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 26 (by decide)) 14978 2886⟩)
(.leaf ⟨(.a 16 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 26 (by decide)) 14979 2910⟩)))))))
(.branch 15005
(.branch 14993
(.branch 14987
(.branch 14984
(.branch 14982
(.leaf ⟨(.a 17 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 26 (by decide)) 14980 2933⟩)
(.branch 14983
(.leaf ⟨(.a 18 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 26 (by decide)) 14981 2955⟩)
(.leaf ⟨(.a 19 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 26 (by decide)) 14982 2976⟩)))
(.branch 14985
(.leaf ⟨(.a 20 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 26 (by decide)) 14983 2996⟩)
(.branch 14986
(.leaf ⟨(.a 21 26),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 26 (by decide)) 14984 3015⟩)
(.leaf ⟨(.a 22 26),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 21 26 (by decide)) 14985 3033⟩))))
(.branch 14990
(.branch 14988
(.leaf ⟨(.a 23 26),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 22 26 (by decide)) 14986 3050⟩)
(.branch 14989
(.leaf ⟨(.a 24 26),2720180286803622422290000000000000000000000000000000000000000000000,.step (.aPartition 23 26 (by decide)) 14987 3066⟩)
(.leaf ⟨(.a 25 26),199308131046287461187290000000000000000000000000000000000000000000000,.step (.aPartition 24 26 (by decide)) 14988 3081⟩)))
(.branch 14991
(.leaf ⟨(.a 26 26),199308131046287461187290000000000000000000000000000000000000000000000,.step (.aPartition 25 26 (by decide)) 14989 3095⟩)
(.branch 14992
(.leaf ⟨(.a 1 27),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 27 (by decide)) 27 2446⟩)
(.leaf ⟨(.a 2 27),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 27 (by decide)) 14991 2484⟩)))))
(.branch 14999
(.branch 14996
(.branch 14994
(.leaf ⟨(.a 3 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 27 (by decide)) 14992 2521⟩)
(.branch 14995
(.leaf ⟨(.a 4 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 27 (by decide)) 14993 2557⟩)
(.leaf ⟨(.a 5 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 27 (by decide)) 14994 2592⟩)))
(.branch 14997
(.leaf ⟨(.a 6 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 27 (by decide)) 14995 2626⟩)
(.branch 14998
(.leaf ⟨(.a 7 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 27 (by decide)) 14996 2659⟩)
(.leaf ⟨(.a 8 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 27 (by decide)) 14997 2691⟩))))
(.branch 15002
(.branch 15000
(.leaf ⟨(.a 9 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 27 (by decide)) 14998 2722⟩)
(.branch 15001
(.leaf ⟨(.a 10 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 27 (by decide)) 14999 2752⟩)
(.leaf ⟨(.a 11 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 27 (by decide)) 15000 2781⟩)))
(.branch 15003
(.leaf ⟨(.a 12 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 27 (by decide)) 15001 2809⟩)
(.branch 15004
(.leaf ⟨(.a 13 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 27 (by decide)) 15002 2836⟩)
(.leaf ⟨(.a 14 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 27 (by decide)) 15003 2862⟩))))))
(.branch 15017
(.branch 15011
(.branch 15008
(.branch 15006
(.leaf ⟨(.a 15 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 27 (by decide)) 15004 2887⟩)
(.branch 15007
(.leaf ⟨(.a 16 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 27 (by decide)) 15005 2911⟩)
(.leaf ⟨(.a 17 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 27 (by decide)) 15006 2934⟩)))
(.branch 15009
(.leaf ⟨(.a 18 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 27 (by decide)) 15007 2956⟩)
(.branch 15010
(.leaf ⟨(.a 19 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 27 (by decide)) 15008 2977⟩)
(.leaf ⟨(.a 20 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 27 (by decide)) 15009 2997⟩))))
(.branch 15014
(.branch 15012
(.leaf ⟨(.a 21 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 27 (by decide)) 15010 3016⟩)
(.branch 15013
(.leaf ⟨(.a 22 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 27 (by decide)) 15011 3034⟩)
(.leaf ⟨(.a 23 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 27 (by decide)) 15012 3051⟩)))
(.branch 15015
(.leaf ⟨(.a 24 27),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 27 (by decide)) 15013 3067⟩)
(.branch 15016
(.leaf ⟨(.a 25 27),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 27 (by decide)) 15014 3082⟩)
(.leaf ⟨(.a 26 27),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 27 (by decide)) 15015 3096⟩)))))
(.branch 15023
(.branch 15020
(.branch 15018
(.leaf ⟨(.a 27 27),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 27 (by decide)) 15016 3109⟩)
(.branch 15019
(.leaf ⟨(.a 1 28),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 28 (by decide)) 28 2447⟩)
(.leaf ⟨(.a 2 28),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 28 (by decide)) 15018 2485⟩)))
(.branch 15021
(.leaf ⟨(.a 3 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 28 (by decide)) 15019 2522⟩)
(.branch 15022
(.leaf ⟨(.a 4 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 28 (by decide)) 15020 2558⟩)
(.leaf ⟨(.a 5 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 28 (by decide)) 15021 2593⟩))))
(.branch 15026
(.branch 15024
(.leaf ⟨(.a 6 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 28 (by decide)) 15022 2627⟩)
(.branch 15025
(.leaf ⟨(.a 7 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 28 (by decide)) 15023 2660⟩)
(.leaf ⟨(.a 8 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 28 (by decide)) 15024 2692⟩)))
(.branch 15028
(.branch 15027
(.leaf ⟨(.a 9 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 28 (by decide)) 15025 2723⟩)
(.leaf ⟨(.a 10 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 28 (by decide)) 15026 2753⟩))
(.branch 15029
(.leaf ⟨(.a 11 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 28 (by decide)) 15027 2782⟩)
(.leaf ⟨(.a 12 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 28 (by decide)) 15028 2810⟩))))))))))
(.branch 15225
(.branch 15127
(.branch 15078
(.branch 15054
(.branch 15042
(.branch 15036
(.branch 15033
(.branch 15031
(.leaf ⟨(.a 13 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 28 (by decide)) 15029 2837⟩)
(.branch 15032
(.leaf ⟨(.a 14 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 28 (by decide)) 15030 2863⟩)
(.leaf ⟨(.a 15 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 28 (by decide)) 15031 2888⟩)))
(.branch 15034
(.leaf ⟨(.a 16 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 28 (by decide)) 15032 2912⟩)
(.branch 15035
(.leaf ⟨(.a 17 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 28 (by decide)) 15033 2935⟩)
(.leaf ⟨(.a 18 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 28 (by decide)) 15034 2957⟩))))
(.branch 15039
(.branch 15037
(.leaf ⟨(.a 19 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 28 (by decide)) 15035 2978⟩)
(.branch 15038
(.leaf ⟨(.a 20 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 28 (by decide)) 15036 2998⟩)
(.leaf ⟨(.a 21 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 28 (by decide)) 15037 3017⟩)))
(.branch 15040
(.leaf ⟨(.a 22 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 28 (by decide)) 15038 3035⟩)
(.branch 15041
(.leaf ⟨(.a 23 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 28 (by decide)) 15039 3052⟩)
(.leaf ⟨(.a 24 28),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 28 (by decide)) 15040 3068⟩)))))
(.branch 15048
(.branch 15045
(.branch 15043
(.leaf ⟨(.a 25 28),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 28 (by decide)) 15041 3083⟩)
(.branch 15044
(.leaf ⟨(.a 26 28),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 28 (by decide)) 15042 3097⟩)
(.leaf ⟨(.a 27 28),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 28 (by decide)) 15043 3110⟩)))
(.branch 15046
(.leaf ⟨(.a 28 28),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 27 28 (by decide)) 15044 3122⟩)
(.branch 15047
(.leaf ⟨(.a 1 29),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 29 (by decide)) 29 2448⟩)
(.leaf ⟨(.a 2 29),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 29 (by decide)) 15046 2486⟩))))
(.branch 15051
(.branch 15049
(.leaf ⟨(.a 3 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 29 (by decide)) 15047 2523⟩)
(.branch 15050
(.leaf ⟨(.a 4 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 29 (by decide)) 15048 2559⟩)
(.leaf ⟨(.a 5 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 29 (by decide)) 15049 2594⟩)))
(.branch 15052
(.leaf ⟨(.a 6 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 29 (by decide)) 15050 2628⟩)
(.branch 15053
(.leaf ⟨(.a 7 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 29 (by decide)) 15051 2661⟩)
(.leaf ⟨(.a 8 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 29 (by decide)) 15052 2693⟩))))))
(.branch 15066
(.branch 15060
(.branch 15057
(.branch 15055
(.leaf ⟨(.a 9 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 29 (by decide)) 15053 2724⟩)
(.branch 15056
(.leaf ⟨(.a 10 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 29 (by decide)) 15054 2754⟩)
(.leaf ⟨(.a 11 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 29 (by decide)) 15055 2783⟩)))
(.branch 15058
(.leaf ⟨(.a 12 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 29 (by decide)) 15056 2811⟩)
(.branch 15059
(.leaf ⟨(.a 13 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 29 (by decide)) 15057 2838⟩)
(.leaf ⟨(.a 14 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 29 (by decide)) 15058 2864⟩))))
(.branch 15063
(.branch 15061
(.leaf ⟨(.a 15 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 29 (by decide)) 15059 2889⟩)
(.branch 15062
(.leaf ⟨(.a 16 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 29 (by decide)) 15060 2913⟩)
(.leaf ⟨(.a 17 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 29 (by decide)) 15061 2936⟩)))
(.branch 15064
(.leaf ⟨(.a 18 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 29 (by decide)) 15062 2958⟩)
(.branch 15065
(.leaf ⟨(.a 19 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 29 (by decide)) 15063 2979⟩)
(.leaf ⟨(.a 20 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 29 (by decide)) 15064 2999⟩)))))
(.branch 15072
(.branch 15069
(.branch 15067
(.leaf ⟨(.a 21 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 29 (by decide)) 15065 3018⟩)
(.branch 15068
(.leaf ⟨(.a 22 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 29 (by decide)) 15066 3036⟩)
(.leaf ⟨(.a 23 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 29 (by decide)) 15067 3053⟩)))
(.branch 15070
(.leaf ⟨(.a 24 29),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 29 (by decide)) 15068 3069⟩)
(.branch 15071
(.leaf ⟨(.a 25 29),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 29 (by decide)) 15069 3084⟩)
(.leaf ⟨(.a 26 29),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 29 (by decide)) 15070 3098⟩))))
(.branch 15075
(.branch 15073
(.leaf ⟨(.a 27 29),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 29 (by decide)) 15071 3111⟩)
(.branch 15074
(.leaf ⟨(.a 28 29),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 27 29 (by decide)) 15072 3123⟩)
(.leaf ⟨(.a 29 29),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 28 29 (by decide)) 15073 3134⟩)))
(.branch 15076
(.leaf ⟨(.a 1 30),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 30 (by decide)) 30 2449⟩)
(.branch 15077
(.leaf ⟨(.a 2 30),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 30 (by decide)) 15075 2487⟩)
(.leaf ⟨(.a 3 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 30 (by decide)) 15076 2524⟩)))))))
(.branch 15102
(.branch 15090
(.branch 15084
(.branch 15081
(.branch 15079
(.leaf ⟨(.a 4 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 30 (by decide)) 15077 2560⟩)
(.branch 15080
(.leaf ⟨(.a 5 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 30 (by decide)) 15078 2595⟩)
(.leaf ⟨(.a 6 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 30 (by decide)) 15079 2629⟩)))
(.branch 15082
(.leaf ⟨(.a 7 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 30 (by decide)) 15080 2662⟩)
(.branch 15083
(.leaf ⟨(.a 8 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 30 (by decide)) 15081 2694⟩)
(.leaf ⟨(.a 9 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 30 (by decide)) 15082 2725⟩))))
(.branch 15087
(.branch 15085
(.leaf ⟨(.a 10 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 30 (by decide)) 15083 2755⟩)
(.branch 15086
(.leaf ⟨(.a 11 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 30 (by decide)) 15084 2784⟩)
(.leaf ⟨(.a 12 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 30 (by decide)) 15085 2812⟩)))
(.branch 15088
(.leaf ⟨(.a 13 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 30 (by decide)) 15086 2839⟩)
(.branch 15089
(.leaf ⟨(.a 14 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 30 (by decide)) 15087 2865⟩)
(.leaf ⟨(.a 15 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 30 (by decide)) 15088 2890⟩)))))
(.branch 15096
(.branch 15093
(.branch 15091
(.leaf ⟨(.a 16 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 30 (by decide)) 15089 2914⟩)
(.branch 15092
(.leaf ⟨(.a 17 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 30 (by decide)) 15090 2937⟩)
(.leaf ⟨(.a 18 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 30 (by decide)) 15091 2959⟩)))
(.branch 15094
(.leaf ⟨(.a 19 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 30 (by decide)) 15092 2980⟩)
(.branch 15095
(.leaf ⟨(.a 20 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 30 (by decide)) 15093 3000⟩)
(.leaf ⟨(.a 21 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 30 (by decide)) 15094 3019⟩))))
(.branch 15099
(.branch 15097
(.leaf ⟨(.a 22 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 30 (by decide)) 15095 3037⟩)
(.branch 15098
(.leaf ⟨(.a 23 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 30 (by decide)) 15096 3054⟩)
(.leaf ⟨(.a 24 30),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 30 (by decide)) 15097 3070⟩)))
(.branch 15100
(.leaf ⟨(.a 25 30),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 30 (by decide)) 15098 3085⟩)
(.branch 15101
(.leaf ⟨(.a 26 30),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 30 (by decide)) 15099 3099⟩)
(.leaf ⟨(.a 27 30),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 30 (by decide)) 15100 3112⟩))))))
(.branch 15114
(.branch 15108
(.branch 15105
(.branch 15103
(.leaf ⟨(.a 28 30),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 27 30 (by decide)) 15101 3124⟩)
(.branch 15104
(.leaf ⟨(.a 29 30),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 28 30 (by decide)) 15102 3135⟩)
(.leaf ⟨(.a 30 30),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 29 30 (by decide)) 15103 3145⟩)))
(.branch 15106
(.leaf ⟨(.a 1 31),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 31 (by decide)) 31 2450⟩)
(.branch 15107
(.leaf ⟨(.a 2 31),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 31 (by decide)) 15105 2488⟩)
(.leaf ⟨(.a 3 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 31 (by decide)) 15106 2525⟩))))
(.branch 15111
(.branch 15109
(.leaf ⟨(.a 4 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 31 (by decide)) 15107 2561⟩)
(.branch 15110
(.leaf ⟨(.a 5 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 31 (by decide)) 15108 2596⟩)
(.leaf ⟨(.a 6 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 31 (by decide)) 15109 2630⟩)))
(.branch 15112
(.leaf ⟨(.a 7 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 31 (by decide)) 15110 2663⟩)
(.branch 15113
(.leaf ⟨(.a 8 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 31 (by decide)) 15111 2695⟩)
(.leaf ⟨(.a 9 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 31 (by decide)) 15112 2726⟩)))))
(.branch 15120
(.branch 15117
(.branch 15115
(.leaf ⟨(.a 10 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 31 (by decide)) 15113 2756⟩)
(.branch 15116
(.leaf ⟨(.a 11 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 31 (by decide)) 15114 2785⟩)
(.leaf ⟨(.a 12 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 31 (by decide)) 15115 2813⟩)))
(.branch 15118
(.leaf ⟨(.a 13 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 31 (by decide)) 15116 2840⟩)
(.branch 15119
(.leaf ⟨(.a 14 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 31 (by decide)) 15117 2866⟩)
(.leaf ⟨(.a 15 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 31 (by decide)) 15118 2891⟩))))
(.branch 15123
(.branch 15121
(.leaf ⟨(.a 16 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 31 (by decide)) 15119 2915⟩)
(.branch 15122
(.leaf ⟨(.a 17 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 31 (by decide)) 15120 2938⟩)
(.leaf ⟨(.a 18 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 31 (by decide)) 15121 2960⟩)))
(.branch 15125
(.branch 15124
(.leaf ⟨(.a 19 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 31 (by decide)) 15122 2981⟩)
(.leaf ⟨(.a 20 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 31 (by decide)) 15123 3001⟩))
(.branch 15126
(.leaf ⟨(.a 21 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 31 (by decide)) 15124 3020⟩)
(.leaf ⟨(.a 22 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 31 (by decide)) 15125 3038⟩))))))))
(.branch 15176
(.branch 15151
(.branch 15139
(.branch 15133
(.branch 15130
(.branch 15128
(.leaf ⟨(.a 23 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 31 (by decide)) 15126 3055⟩)
(.branch 15129
(.leaf ⟨(.a 24 31),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 31 (by decide)) 15127 3071⟩)
(.leaf ⟨(.a 25 31),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 31 (by decide)) 15128 3086⟩)))
(.branch 15131
(.leaf ⟨(.a 26 31),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 31 (by decide)) 15129 3100⟩)
(.branch 15132
(.leaf ⟨(.a 27 31),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 31 (by decide)) 15130 3113⟩)
(.leaf ⟨(.a 28 31),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 27 31 (by decide)) 15131 3125⟩))))
(.branch 15136
(.branch 15134
(.leaf ⟨(.a 29 31),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 28 31 (by decide)) 15132 3136⟩)
(.branch 15135
(.leaf ⟨(.a 30 31),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 29 31 (by decide)) 15133 3146⟩)
(.leaf ⟨(.a 31 31),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 30 31 (by decide)) 15134 3155⟩)))
(.branch 15137
(.leaf ⟨(.a 1 32),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 0 32 (by decide)) 32 2451⟩)
(.branch 15138
(.leaf ⟨(.a 2 32),18775793774379701030000000000000000000000000000000000000000000000,.step (.aPartition 1 32 (by decide)) 15136 2489⟩)
(.leaf ⟨(.a 3 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 2 32 (by decide)) 15137 2526⟩)))))
(.branch 15145
(.branch 15142
(.branch 15140
(.leaf ⟨(.a 4 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 3 32 (by decide)) 15138 2562⟩)
(.branch 15141
(.leaf ⟨(.a 5 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 4 32 (by decide)) 15139 2597⟩)
(.leaf ⟨(.a 6 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 5 32 (by decide)) 15140 2631⟩)))
(.branch 15143
(.leaf ⟨(.a 7 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 6 32 (by decide)) 15141 2664⟩)
(.branch 15144
(.leaf ⟨(.a 8 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 7 32 (by decide)) 15142 2696⟩)
(.leaf ⟨(.a 9 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 8 32 (by decide)) 15143 2727⟩))))
(.branch 15148
(.branch 15146
(.leaf ⟨(.a 10 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 9 32 (by decide)) 15144 2757⟩)
(.branch 15147
(.leaf ⟨(.a 11 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 10 32 (by decide)) 15145 2786⟩)
(.leaf ⟨(.a 12 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 11 32 (by decide)) 15146 2814⟩)))
(.branch 15149
(.leaf ⟨(.a 13 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 12 32 (by decide)) 15147 2841⟩)
(.branch 15150
(.leaf ⟨(.a 14 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 13 32 (by decide)) 15148 2867⟩)
(.leaf ⟨(.a 15 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 14 32 (by decide)) 15149 2892⟩))))))
(.branch 15163
(.branch 15157
(.branch 15154
(.branch 15152
(.leaf ⟨(.a 16 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 15 32 (by decide)) 15150 2916⟩)
(.branch 15153
(.leaf ⟨(.a 17 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 16 32 (by decide)) 15151 2939⟩)
(.leaf ⟨(.a 18 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 17 32 (by decide)) 15152 2961⟩)))
(.branch 15155
(.leaf ⟨(.a 19 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 18 32 (by decide)) 15153 2982⟩)
(.branch 15156
(.leaf ⟨(.a 20 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 19 32 (by decide)) 15154 3002⟩)
(.leaf ⟨(.a 21 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 20 32 (by decide)) 15155 3021⟩))))
(.branch 15160
(.branch 15158
(.leaf ⟨(.a 22 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 21 32 (by decide)) 15156 3039⟩)
(.branch 15159
(.leaf ⟨(.a 23 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 22 32 (by decide)) 15157 3056⟩)
(.leaf ⟨(.a 24 32),1324099234304404287290000000000000000000000000000000000000000000000,.step (.aPartition 23 32 (by decide)) 15158 3072⟩)))
(.branch 15161
(.leaf ⟨(.a 25 32),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 24 32 (by decide)) 15159 3087⟩)
(.branch 15162
(.leaf ⟨(.a 26 32),6079405068185023187290000000000000000000000000000000000000000000000,.step (.aPartition 25 32 (by decide)) 15160 3101⟩)
(.leaf ⟨(.a 27 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 26 32 (by decide)) 15161 3114⟩)))))
(.branch 15169
(.branch 15166
(.branch 15164
(.leaf ⟨(.a 28 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 27 32 (by decide)) 15162 3126⟩)
(.branch 15165
(.leaf ⟨(.a 29 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 28 32 (by decide)) 15163 3137⟩)
(.leaf ⟨(.a 30 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 29 32 (by decide)) 15164 3147⟩)))
(.branch 15167
(.leaf ⟨(.a 31 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 30 32 (by decide)) 15165 3156⟩)
(.branch 15168
(.leaf ⟨(.a 32 32),199272376530305111187290000000000000000000000000000000000000000000000,.step (.aPartition 31 32 (by decide)) 15166 3164⟩)
(.leaf ⟨(.a 1 33),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 33 (by decide)) 33 2452⟩))))
(.branch 15172
(.branch 15170
(.leaf ⟨(.a 2 33),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 33 (by decide)) 15168 2490⟩)
(.branch 15171
(.leaf ⟨(.a 3 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 33 (by decide)) 15169 2527⟩)
(.leaf ⟨(.a 4 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 33 (by decide)) 15170 2563⟩)))
(.branch 15174
(.branch 15173
(.leaf ⟨(.a 5 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 33 (by decide)) 15171 2598⟩)
(.leaf ⟨(.a 6 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 33 (by decide)) 15172 2632⟩))
(.branch 15175
(.leaf ⟨(.a 7 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 33 (by decide)) 15173 2665⟩)
(.leaf ⟨(.a 8 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 33 (by decide)) 15174 2697⟩)))))))
(.branch 15200
(.branch 15188
(.branch 15182
(.branch 15179
(.branch 15177
(.leaf ⟨(.a 9 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 33 (by decide)) 15175 2728⟩)
(.branch 15178
(.leaf ⟨(.a 10 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 33 (by decide)) 15176 2758⟩)
(.leaf ⟨(.a 11 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 33 (by decide)) 15177 2787⟩)))
(.branch 15180
(.leaf ⟨(.a 12 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 33 (by decide)) 15178 2815⟩)
(.branch 15181
(.leaf ⟨(.a 13 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 33 (by decide)) 15179 2842⟩)
(.leaf ⟨(.a 14 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 33 (by decide)) 15180 2868⟩))))
(.branch 15185
(.branch 15183
(.leaf ⟨(.a 15 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 33 (by decide)) 15181 2893⟩)
(.branch 15184
(.leaf ⟨(.a 16 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 33 (by decide)) 15182 2917⟩)
(.leaf ⟨(.a 17 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 33 (by decide)) 15183 2940⟩)))
(.branch 15186
(.leaf ⟨(.a 18 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 33 (by decide)) 15184 2962⟩)
(.branch 15187
(.leaf ⟨(.a 19 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 33 (by decide)) 15185 2983⟩)
(.leaf ⟨(.a 20 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 33 (by decide)) 15186 3003⟩)))))
(.branch 15194
(.branch 15191
(.branch 15189
(.leaf ⟨(.a 21 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 33 (by decide)) 15187 3022⟩)
(.branch 15190
(.leaf ⟨(.a 22 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 33 (by decide)) 15188 3040⟩)
(.leaf ⟨(.a 23 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 33 (by decide)) 15189 3057⟩)))
(.branch 15192
(.leaf ⟨(.a 24 33),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 33 (by decide)) 15190 3073⟩)
(.branch 15193
(.leaf ⟨(.a 25 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 33 (by decide)) 15191 3088⟩)
(.leaf ⟨(.a 26 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 33 (by decide)) 15192 3102⟩))))
(.branch 15197
(.branch 15195
(.leaf ⟨(.a 27 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 33 (by decide)) 15193 3115⟩)
(.branch 15196
(.leaf ⟨(.a 28 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 33 (by decide)) 15194 3127⟩)
(.leaf ⟨(.a 29 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 33 (by decide)) 15195 3138⟩)))
(.branch 15198
(.leaf ⟨(.a 30 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 33 (by decide)) 15196 3148⟩)
(.branch 15199
(.leaf ⟨(.a 31 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 33 (by decide)) 15197 3157⟩)
(.leaf ⟨(.a 32 33),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 33 (by decide)) 15198 3165⟩))))))
(.branch 15212
(.branch 15206
(.branch 15203
(.branch 15201
(.leaf ⟨(.a 33 33),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 32 33 (by decide)) 15199 3172⟩)
(.branch 15202
(.leaf ⟨(.a 1 34),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 34 (by decide)) 34 2453⟩)
(.leaf ⟨(.a 2 34),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 34 (by decide)) 15201 2491⟩)))
(.branch 15204
(.leaf ⟨(.a 3 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 34 (by decide)) 15202 2528⟩)
(.branch 15205
(.leaf ⟨(.a 4 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 34 (by decide)) 15203 2564⟩)
(.leaf ⟨(.a 5 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 34 (by decide)) 15204 2599⟩))))
(.branch 15209
(.branch 15207
(.leaf ⟨(.a 6 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 34 (by decide)) 15205 2633⟩)
(.branch 15208
(.leaf ⟨(.a 7 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 34 (by decide)) 15206 2666⟩)
(.leaf ⟨(.a 8 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 34 (by decide)) 15207 2698⟩)))
(.branch 15210
(.leaf ⟨(.a 9 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 34 (by decide)) 15208 2729⟩)
(.branch 15211
(.leaf ⟨(.a 10 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 34 (by decide)) 15209 2759⟩)
(.leaf ⟨(.a 11 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 34 (by decide)) 15210 2788⟩)))))
(.branch 15218
(.branch 15215
(.branch 15213
(.leaf ⟨(.a 12 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 34 (by decide)) 15211 2816⟩)
(.branch 15214
(.leaf ⟨(.a 13 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 34 (by decide)) 15212 2843⟩)
(.leaf ⟨(.a 14 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 34 (by decide)) 15213 2869⟩)))
(.branch 15216
(.leaf ⟨(.a 15 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 34 (by decide)) 15214 2894⟩)
(.branch 15217
(.leaf ⟨(.a 16 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 34 (by decide)) 15215 2918⟩)
(.leaf ⟨(.a 17 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 34 (by decide)) 15216 2941⟩))))
(.branch 15221
(.branch 15219
(.leaf ⟨(.a 18 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 34 (by decide)) 15217 2963⟩)
(.branch 15220
(.leaf ⟨(.a 19 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 34 (by decide)) 15218 2984⟩)
(.leaf ⟨(.a 20 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 34 (by decide)) 15219 3004⟩)))
(.branch 15223
(.branch 15222
(.leaf ⟨(.a 21 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 34 (by decide)) 15220 3023⟩)
(.leaf ⟨(.a 22 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 34 (by decide)) 15221 3041⟩))
(.branch 15224
(.leaf ⟨(.a 23 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 34 (by decide)) 15222 3058⟩)
(.leaf ⟨(.a 24 34),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 34 (by decide)) 15223 3074⟩)))))))))
(.branch 15322
(.branch 15273
(.branch 15249
(.branch 15237
(.branch 15231
(.branch 15228
(.branch 15226
(.leaf ⟨(.a 25 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 34 (by decide)) 15224 3089⟩)
(.branch 15227
(.leaf ⟨(.a 26 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 34 (by decide)) 15225 3103⟩)
(.leaf ⟨(.a 27 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 34 (by decide)) 15226 3116⟩)))
(.branch 15229
(.leaf ⟨(.a 28 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 34 (by decide)) 15227 3128⟩)
(.branch 15230
(.leaf ⟨(.a 29 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 34 (by decide)) 15228 3139⟩)
(.leaf ⟨(.a 30 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 34 (by decide)) 15229 3149⟩))))
(.branch 15234
(.branch 15232
(.leaf ⟨(.a 31 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 34 (by decide)) 15230 3158⟩)
(.branch 15233
(.leaf ⟨(.a 32 34),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 34 (by decide)) 15231 3166⟩)
(.leaf ⟨(.a 33 34),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 32 34 (by decide)) 15232 3173⟩)))
(.branch 15235
(.leaf ⟨(.a 34 34),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 33 34 (by decide)) 15233 3179⟩)
(.branch 15236
(.leaf ⟨(.a 1 35),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 35 (by decide)) 35 2454⟩)
(.leaf ⟨(.a 2 35),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 35 (by decide)) 15235 2492⟩)))))
(.branch 15243
(.branch 15240
(.branch 15238
(.leaf ⟨(.a 3 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 35 (by decide)) 15236 2529⟩)
(.branch 15239
(.leaf ⟨(.a 4 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 35 (by decide)) 15237 2565⟩)
(.leaf ⟨(.a 5 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 35 (by decide)) 15238 2600⟩)))
(.branch 15241
(.leaf ⟨(.a 6 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 35 (by decide)) 15239 2634⟩)
(.branch 15242
(.leaf ⟨(.a 7 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 35 (by decide)) 15240 2667⟩)
(.leaf ⟨(.a 8 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 35 (by decide)) 15241 2699⟩))))
(.branch 15246
(.branch 15244
(.leaf ⟨(.a 9 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 35 (by decide)) 15242 2730⟩)
(.branch 15245
(.leaf ⟨(.a 10 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 35 (by decide)) 15243 2760⟩)
(.leaf ⟨(.a 11 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 35 (by decide)) 15244 2789⟩)))
(.branch 15247
(.leaf ⟨(.a 12 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 35 (by decide)) 15245 2817⟩)
(.branch 15248
(.leaf ⟨(.a 13 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 35 (by decide)) 15246 2844⟩)
(.leaf ⟨(.a 14 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 35 (by decide)) 15247 2870⟩))))))
(.branch 15261
(.branch 15255
(.branch 15252
(.branch 15250
(.leaf ⟨(.a 15 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 35 (by decide)) 15248 2895⟩)
(.branch 15251
(.leaf ⟨(.a 16 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 35 (by decide)) 15249 2919⟩)
(.leaf ⟨(.a 17 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 35 (by decide)) 15250 2942⟩)))
(.branch 15253
(.leaf ⟨(.a 18 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 35 (by decide)) 15251 2964⟩)
(.branch 15254
(.leaf ⟨(.a 19 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 35 (by decide)) 15252 2985⟩)
(.leaf ⟨(.a 20 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 35 (by decide)) 15253 3005⟩))))
(.branch 15258
(.branch 15256
(.leaf ⟨(.a 21 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 35 (by decide)) 15254 3024⟩)
(.branch 15257
(.leaf ⟨(.a 22 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 35 (by decide)) 15255 3042⟩)
(.leaf ⟨(.a 23 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 35 (by decide)) 15256 3059⟩)))
(.branch 15259
(.leaf ⟨(.a 24 35),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 35 (by decide)) 15257 3075⟩)
(.branch 15260
(.leaf ⟨(.a 25 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 35 (by decide)) 15258 3090⟩)
(.leaf ⟨(.a 26 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 35 (by decide)) 15259 3104⟩)))))
(.branch 15267
(.branch 15264
(.branch 15262
(.leaf ⟨(.a 27 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 35 (by decide)) 15260 3117⟩)
(.branch 15263
(.leaf ⟨(.a 28 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 35 (by decide)) 15261 3129⟩)
(.leaf ⟨(.a 29 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 35 (by decide)) 15262 3140⟩)))
(.branch 15265
(.leaf ⟨(.a 30 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 35 (by decide)) 15263 3150⟩)
(.branch 15266
(.leaf ⟨(.a 31 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 35 (by decide)) 15264 3159⟩)
(.leaf ⟨(.a 32 35),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 35 (by decide)) 15265 3167⟩))))
(.branch 15270
(.branch 15268
(.leaf ⟨(.a 33 35),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 32 35 (by decide)) 15266 3174⟩)
(.branch 15269
(.leaf ⟨(.a 34 35),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 33 35 (by decide)) 15267 3180⟩)
(.leaf ⟨(.a 35 35),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 34 35 (by decide)) 15268 3185⟩)))
(.branch 15271
(.leaf ⟨(.a 1 36),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 36 (by decide)) 36 2455⟩)
(.branch 15272
(.leaf ⟨(.a 2 36),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 36 (by decide)) 15270 2493⟩)
(.leaf ⟨(.a 3 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 36 (by decide)) 15271 2530⟩)))))))
(.branch 15297
(.branch 15285
(.branch 15279
(.branch 15276
(.branch 15274
(.leaf ⟨(.a 4 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 36 (by decide)) 15272 2566⟩)
(.branch 15275
(.leaf ⟨(.a 5 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 36 (by decide)) 15273 2601⟩)
(.leaf ⟨(.a 6 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 36 (by decide)) 15274 2635⟩)))
(.branch 15277
(.leaf ⟨(.a 7 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 36 (by decide)) 15275 2668⟩)
(.branch 15278
(.leaf ⟨(.a 8 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 36 (by decide)) 15276 2700⟩)
(.leaf ⟨(.a 9 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 36 (by decide)) 15277 2731⟩))))
(.branch 15282
(.branch 15280
(.leaf ⟨(.a 10 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 36 (by decide)) 15278 2761⟩)
(.branch 15281
(.leaf ⟨(.a 11 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 36 (by decide)) 15279 2790⟩)
(.leaf ⟨(.a 12 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 36 (by decide)) 15280 2818⟩)))
(.branch 15283
(.leaf ⟨(.a 13 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 36 (by decide)) 15281 2845⟩)
(.branch 15284
(.leaf ⟨(.a 14 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 36 (by decide)) 15282 2871⟩)
(.leaf ⟨(.a 15 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 36 (by decide)) 15283 2896⟩)))))
(.branch 15291
(.branch 15288
(.branch 15286
(.leaf ⟨(.a 16 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 36 (by decide)) 15284 2920⟩)
(.branch 15287
(.leaf ⟨(.a 17 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 36 (by decide)) 15285 2943⟩)
(.leaf ⟨(.a 18 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 36 (by decide)) 15286 2965⟩)))
(.branch 15289
(.leaf ⟨(.a 19 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 36 (by decide)) 15287 2986⟩)
(.branch 15290
(.leaf ⟨(.a 20 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 36 (by decide)) 15288 3006⟩)
(.leaf ⟨(.a 21 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 36 (by decide)) 15289 3025⟩))))
(.branch 15294
(.branch 15292
(.leaf ⟨(.a 22 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 36 (by decide)) 15290 3043⟩)
(.branch 15293
(.leaf ⟨(.a 23 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 36 (by decide)) 15291 3060⟩)
(.leaf ⟨(.a 24 36),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 36 (by decide)) 15292 3076⟩)))
(.branch 15295
(.leaf ⟨(.a 25 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 36 (by decide)) 15293 3091⟩)
(.branch 15296
(.leaf ⟨(.a 26 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 36 (by decide)) 15294 3105⟩)
(.leaf ⟨(.a 27 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 36 (by decide)) 15295 3118⟩))))))
(.branch 15309
(.branch 15303
(.branch 15300
(.branch 15298
(.leaf ⟨(.a 28 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 36 (by decide)) 15296 3130⟩)
(.branch 15299
(.leaf ⟨(.a 29 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 36 (by decide)) 15297 3141⟩)
(.leaf ⟨(.a 30 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 36 (by decide)) 15298 3151⟩)))
(.branch 15301
(.leaf ⟨(.a 31 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 36 (by decide)) 15299 3160⟩)
(.branch 15302
(.leaf ⟨(.a 32 36),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 36 (by decide)) 15300 3168⟩)
(.leaf ⟨(.a 33 36),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 32 36 (by decide)) 15301 3175⟩))))
(.branch 15306
(.branch 15304
(.leaf ⟨(.a 34 36),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 33 36 (by decide)) 15302 3181⟩)
(.branch 15305
(.leaf ⟨(.a 35 36),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 34 36 (by decide)) 15303 3186⟩)
(.leaf ⟨(.a 36 36),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 35 36 (by decide)) 15304 3190⟩)))
(.branch 15307
(.leaf ⟨(.a 1 37),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 37 (by decide)) 37 2456⟩)
(.branch 15308
(.leaf ⟨(.a 2 37),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 37 (by decide)) 15306 2494⟩)
(.leaf ⟨(.a 3 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 37 (by decide)) 15307 2531⟩)))))
(.branch 15315
(.branch 15312
(.branch 15310
(.leaf ⟨(.a 4 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 37 (by decide)) 15308 2567⟩)
(.branch 15311
(.leaf ⟨(.a 5 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 37 (by decide)) 15309 2602⟩)
(.leaf ⟨(.a 6 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 37 (by decide)) 15310 2636⟩)))
(.branch 15313
(.leaf ⟨(.a 7 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 37 (by decide)) 15311 2669⟩)
(.branch 15314
(.leaf ⟨(.a 8 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 37 (by decide)) 15312 2701⟩)
(.leaf ⟨(.a 9 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 37 (by decide)) 15313 2732⟩))))
(.branch 15318
(.branch 15316
(.leaf ⟨(.a 10 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 37 (by decide)) 15314 2762⟩)
(.branch 15317
(.leaf ⟨(.a 11 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 37 (by decide)) 15315 2791⟩)
(.leaf ⟨(.a 12 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 37 (by decide)) 15316 2819⟩)))
(.branch 15320
(.branch 15319
(.leaf ⟨(.a 13 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 37 (by decide)) 15317 2846⟩)
(.leaf ⟨(.a 14 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 37 (by decide)) 15318 2872⟩))
(.branch 15321
(.leaf ⟨(.a 15 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 37 (by decide)) 15319 2897⟩)
(.leaf ⟨(.a 16 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 37 (by decide)) 15320 2921⟩))))))))
(.branch 15371
(.branch 15346
(.branch 15334
(.branch 15328
(.branch 15325
(.branch 15323
(.leaf ⟨(.a 17 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 37 (by decide)) 15321 2944⟩)
(.branch 15324
(.leaf ⟨(.a 18 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 37 (by decide)) 15322 2966⟩)
(.leaf ⟨(.a 19 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 37 (by decide)) 15323 2987⟩)))
(.branch 15326
(.leaf ⟨(.a 20 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 37 (by decide)) 15324 3007⟩)
(.branch 15327
(.leaf ⟨(.a 21 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 37 (by decide)) 15325 3026⟩)
(.leaf ⟨(.a 22 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 37 (by decide)) 15326 3044⟩))))
(.branch 15331
(.branch 15329
(.leaf ⟨(.a 23 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 37 (by decide)) 15327 3061⟩)
(.branch 15330
(.leaf ⟨(.a 24 37),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 37 (by decide)) 15328 3077⟩)
(.leaf ⟨(.a 25 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 37 (by decide)) 15329 3092⟩)))
(.branch 15332
(.leaf ⟨(.a 26 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 37 (by decide)) 15330 3106⟩)
(.branch 15333
(.leaf ⟨(.a 27 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 37 (by decide)) 15331 3119⟩)
(.leaf ⟨(.a 28 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 37 (by decide)) 15332 3131⟩)))))
(.branch 15340
(.branch 15337
(.branch 15335
(.leaf ⟨(.a 29 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 37 (by decide)) 15333 3142⟩)
(.branch 15336
(.leaf ⟨(.a 30 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 37 (by decide)) 15334 3152⟩)
(.leaf ⟨(.a 31 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 37 (by decide)) 15335 3161⟩)))
(.branch 15338
(.leaf ⟨(.a 32 37),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 37 (by decide)) 15336 3169⟩)
(.branch 15339
(.leaf ⟨(.a 33 37),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 32 37 (by decide)) 15337 3176⟩)
(.leaf ⟨(.a 34 37),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 33 37 (by decide)) 15338 3182⟩))))
(.branch 15343
(.branch 15341
(.leaf ⟨(.a 35 37),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 34 37 (by decide)) 15339 3187⟩)
(.branch 15342
(.leaf ⟨(.a 36 37),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 35 37 (by decide)) 15340 3191⟩)
(.leaf ⟨(.a 37 37),184807210761992453822290000000000000000000000000000000000000000000000,.step (.aPartition 36 37 (by decide)) 15341 3194⟩)))
(.branch 15344
(.leaf ⟨(.a 1 38),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 38 (by decide)) 38 2457⟩)
(.branch 15345
(.leaf ⟨(.a 2 38),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 38 (by decide)) 15343 2495⟩)
(.leaf ⟨(.a 3 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 38 (by decide)) 15344 2532⟩))))))
(.branch 15358
(.branch 15352
(.branch 15349
(.branch 15347
(.leaf ⟨(.a 4 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 38 (by decide)) 15345 2568⟩)
(.branch 15348
(.leaf ⟨(.a 5 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 38 (by decide)) 15346 2603⟩)
(.leaf ⟨(.a 6 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 38 (by decide)) 15347 2637⟩)))
(.branch 15350
(.leaf ⟨(.a 7 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 38 (by decide)) 15348 2670⟩)
(.branch 15351
(.leaf ⟨(.a 8 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 38 (by decide)) 15349 2702⟩)
(.leaf ⟨(.a 9 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 38 (by decide)) 15350 2733⟩))))
(.branch 15355
(.branch 15353
(.leaf ⟨(.a 10 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 38 (by decide)) 15351 2763⟩)
(.branch 15354
(.leaf ⟨(.a 11 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 38 (by decide)) 15352 2792⟩)
(.leaf ⟨(.a 12 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 38 (by decide)) 15353 2820⟩)))
(.branch 15356
(.leaf ⟨(.a 13 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 38 (by decide)) 15354 2847⟩)
(.branch 15357
(.leaf ⟨(.a 14 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 38 (by decide)) 15355 2873⟩)
(.leaf ⟨(.a 15 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 38 (by decide)) 15356 2898⟩)))))
(.branch 15364
(.branch 15361
(.branch 15359
(.leaf ⟨(.a 16 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 38 (by decide)) 15357 2922⟩)
(.branch 15360
(.leaf ⟨(.a 17 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 38 (by decide)) 15358 2945⟩)
(.leaf ⟨(.a 18 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 38 (by decide)) 15359 2967⟩)))
(.branch 15362
(.leaf ⟨(.a 19 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 38 (by decide)) 15360 2988⟩)
(.branch 15363
(.leaf ⟨(.a 20 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 38 (by decide)) 15361 3008⟩)
(.leaf ⟨(.a 21 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 38 (by decide)) 15362 3027⟩))))
(.branch 15367
(.branch 15365
(.leaf ⟨(.a 22 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 38 (by decide)) 15363 3045⟩)
(.branch 15366
(.leaf ⟨(.a 23 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 38 (by decide)) 15364 3062⟩)
(.leaf ⟨(.a 24 38),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 38 (by decide)) 15365 3078⟩)))
(.branch 15369
(.branch 15368
(.leaf ⟨(.a 25 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 38 (by decide)) 15366 3093⟩)
(.leaf ⟨(.a 26 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 38 (by decide)) 15367 3107⟩))
(.branch 15370
(.leaf ⟨(.a 27 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 38 (by decide)) 15368 3120⟩)
(.leaf ⟨(.a 28 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 38 (by decide)) 15369 3132⟩)))))))
(.branch 15395
(.branch 15383
(.branch 15377
(.branch 15374
(.branch 15372
(.leaf ⟨(.a 29 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 38 (by decide)) 15370 3143⟩)
(.branch 15373
(.leaf ⟨(.a 30 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 38 (by decide)) 15371 3153⟩)
(.leaf ⟨(.a 31 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 38 (by decide)) 15372 3162⟩)))
(.branch 15375
(.leaf ⟨(.a 32 38),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 38 (by decide)) 15373 3170⟩)
(.branch 15376
(.leaf ⟨(.a 33 38),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 32 38 (by decide)) 15374 3177⟩)
(.leaf ⟨(.a 34 38),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 33 38 (by decide)) 15375 3183⟩))))
(.branch 15380
(.branch 15378
(.leaf ⟨(.a 35 38),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 34 38 (by decide)) 15376 3188⟩)
(.branch 15379
(.leaf ⟨(.a 36 38),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 35 38 (by decide)) 15377 3192⟩)
(.leaf ⟨(.a 37 38),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 36 38 (by decide)) 15378 3195⟩)))
(.branch 15381
(.leaf ⟨(.a 38 38),184771456246010093822290000000000000000000000000000000000000000000000,.step (.aPartition 37 38 (by decide)) 15379 3197⟩)
(.branch 15382
(.leaf ⟨(.a 1 39),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 0 39 (by decide)) 39 2458⟩)
(.leaf ⟨(.a 2 39),2860043607519469230000000000000000000000000000000000000000000000,.step (.aPartition 1 39 (by decide)) 15381 2496⟩)))))
(.branch 15389
(.branch 15386
(.branch 15384
(.leaf ⟨(.a 3 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 2 39 (by decide)) 15382 2533⟩)
(.branch 15385
(.leaf ⟨(.a 4 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 3 39 (by decide)) 15383 2569⟩)
(.leaf ⟨(.a 5 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 4 39 (by decide)) 15384 2604⟩)))
(.branch 15387
(.leaf ⟨(.a 6 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 5 39 (by decide)) 15385 2638⟩)
(.branch 15388
(.leaf ⟨(.a 7 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 6 39 (by decide)) 15386 2671⟩)
(.leaf ⟨(.a 8 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 7 39 (by decide)) 15387 2703⟩))))
(.branch 15392
(.branch 15390
(.leaf ⟨(.a 9 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 8 39 (by decide)) 15388 2734⟩)
(.branch 15391
(.leaf ⟨(.a 10 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 9 39 (by decide)) 15389 2764⟩)
(.leaf ⟨(.a 11 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 10 39 (by decide)) 15390 2793⟩)))
(.branch 15393
(.leaf ⟨(.a 12 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 11 39 (by decide)) 15391 2821⟩)
(.branch 15394
(.leaf ⟨(.a 13 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 12 39 (by decide)) 15392 2848⟩)
(.leaf ⟨(.a 14 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 13 39 (by decide)) 15393 2874⟩))))))
(.branch 15407
(.branch 15401
(.branch 15398
(.branch 15396
(.leaf ⟨(.a 15 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 14 39 (by decide)) 15394 2899⟩)
(.branch 15397
(.leaf ⟨(.a 16 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 15 39 (by decide)) 15395 2923⟩)
(.leaf ⟨(.a 17 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 16 39 (by decide)) 15396 2946⟩)))
(.branch 15399
(.leaf ⟨(.a 18 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 17 39 (by decide)) 15397 2968⟩)
(.branch 15400
(.leaf ⟨(.a 19 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 18 39 (by decide)) 15398 2989⟩)
(.leaf ⟨(.a 20 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 19 39 (by decide)) 15399 3009⟩))))
(.branch 15404
(.branch 15402
(.leaf ⟨(.a 21 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 20 39 (by decide)) 15400 3028⟩)
(.branch 15403
(.leaf ⟨(.a 22 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 21 39 (by decide)) 15401 3046⟩)
(.leaf ⟨(.a 23 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 22 39 (by decide)) 15402 3063⟩)))
(.branch 15405
(.leaf ⟨(.a 24 39),1246891174460777322290000000000000000000000000000000000000000000000,.step (.aPartition 23 39 (by decide)) 15403 3079⟩)
(.branch 15406
(.leaf ⟨(.a 25 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 24 39 (by decide)) 15404 3094⟩)
(.leaf ⟨(.a 26 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 25 39 (by decide)) 15405 3108⟩)))))
(.branch 15413
(.branch 15410
(.branch 15408
(.leaf ⟨(.a 27 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 26 39 (by decide)) 15406 3121⟩)
(.branch 15409
(.leaf ⟨(.a 28 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 27 39 (by decide)) 15407 3133⟩)
(.leaf ⟨(.a 29 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 28 39 (by decide)) 15408 3144⟩)))
(.branch 15411
(.leaf ⟨(.a 30 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 29 39 (by decide)) 15409 3154⟩)
(.branch 15412
(.leaf ⟨(.a 31 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 30 39 (by decide)) 15410 3163⟩)
(.leaf ⟨(.a 32 39),6002197008341396822290000000000000000000000000000000000000000000000,.step (.aPartition 31 39 (by decide)) 15411 3171⟩))))
(.branch 15416
(.branch 15414
(.leaf ⟨(.a 33 39),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 32 39 (by decide)) 15412 3178⟩)
(.branch 15415
(.leaf ⟨(.a 34 39),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 33 39 (by decide)) 15413 3184⟩)
(.leaf ⟨(.a 35 39),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 34 39 (by decide)) 15414 3189⟩)))
(.branch 15418
(.branch 15417
(.leaf ⟨(.a 36 39),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 35 39 (by decide)) 15415 3193⟩)
(.leaf ⟨(.a 37 39),6034630850133738822290000000000000000000000000000000000000000000000,.step (.aPartition 36 39 (by decide)) 15416 3196⟩))
(.branch 15419
(.leaf ⟨(.a 38 39),184771456246010093822290000000000000000000000000000000000000000000000,.step (.aPartition 37 39 (by decide)) 15417 3198⟩)
(.leaf ⟨(.a 39 39),184771456246010093822290000000000000000000000000000000000000000000000,.step (.aPartition 38 39 (by decide)) 15418 3199⟩))))))))))))

def nodes0 (k : ℕ) : Node 40 :=
  if k<13860 then ⟨coordOfIndex k,rawProfile0 (coordOfIndex k),.input⟩
  else newNodes0.get k

def outputPointers0 : PointerTable :=
(.branch 6930
(.branch 3465
(.branch 1732
(.branch 866
.identity
(.branch 1299
(.branch 1082
(.branch 974
(.branch 920
(.branch 893
.identity
(.branch 906
(.branch 899
.identity
(.branch 902
.identity
(.branch 904
(.branch 903
(.fixed 13970)
.identity)
.identity)))
.identity))
.identity)
.identity)
.identity)
.identity))
.identity)
.identity)
.identity)

def outputIndex0 (c : Coord 40) : ℕ := outputPointers0.get (flatIndex c)
def nodeCount0 : ℕ := 15420

end ThreeBoundNumeric.Endpoint40


